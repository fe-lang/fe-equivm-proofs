import Fe.Sonatina.Stage3.Steps.MemLegSpec
import Fe.Sonatina.Cfg.DomPhi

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

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-! ## The renaming -/

theorem lookup_append_none {l₁ l₂ : List (Nat × Nat)} {x : Nat} (h : l₁.lookup x = none) :
    (l₁ ++ l₂).lookup x = l₂.lookup x := by
  induction l₁ with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hx : x = a
    · rw [S11a.lookup_cons_eq l hx] at h; simp at h
    · rw [S11a.lookup_cons_ne l hx] at h
      rw [List.cons_append, S11a.lookup_cons_ne _ hx]
      exact ih h

theorem lookup_append_some {l₁ l₂ : List (Nat × Nat)} {x d : Nat} (h : l₁.lookup x = some d) :
    (l₁ ++ l₂).lookup x = some d := by
  induction l₁ with
  | nil => simp [List.lookup] at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hx : x = a
    · rw [S11a.lookup_cons_eq l hx] at h
      rw [List.cons_append, S11a.lookup_cons_eq _ hx]
      exact h
    · rw [S11a.lookup_cons_ne l hx] at h
      rw [List.cons_append, S11a.lookup_cons_ne _ hx]
      exact ih h

theorem LegMap.rn_none {m : LegMap} {x : Nat} (h1 : m.ren.lookup x = none)
    (h2 : m.views.lookup x = none) : m.rn x = x := by
  unfold LegMap.rn
  exact S11a.renId_none (by rw [lookup_append_none h1]; exact h2)

theorem LegMap.rn_ren {m : LegMap} {x l : Nat} (h : m.ren.lookup x = some l) : m.rn x = l := by
  unfold LegMap.rn
  exact S11a.renId_some (lookup_append_some h)

theorem LegMap.rn_views {m : LegMap} {x l : Nat} (h1 : m.ren.lookup x = none)
    (h2 : m.views.lookup x = some l) : m.rn x = l := by
  unfold LegMap.rn
  exact S11a.renId_some (by rw [lookup_append_none h1]; exact h2)

/-- An id of the input is, renamed, an id of the input, a load of a scalar `extract_value` from a
    slot, or a snapshot load. -/
theorem LegMap.rn_mem {m : LegMap} {f : HFunc} {x : Nat} (hx : x ∈ f.ids) :
    m.rn x ∈ f.ids ∨ m.rn x ∈ m.ren.map (·.2) ∨ m.rn x ∈ m.views.map (·.2) := by
  unfold LegMap.rn
  rcases S11a.ren_mem (ps := m.ren ++ m.views) (f := f) hx with h | h
  · exact .inl h
  · rw [List.map_append, List.mem_append] at h
    rcases h with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

theorem lookup_keys {l : List (Nat × Nat)} {x : Nat} (h : x ∈ l.map (·.1)) :
    ∃ d, l.lookup x = some d := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    by_cases hx : x = a
    · exact ⟨b, S11a.lookup_cons_eq l hx⟩
    · simp only [List.map_cons, List.mem_cons, hx, false_or] at h
      obtain ⟨d, hd⟩ := ih h
      exact ⟨d, by rw [S11a.lookup_cons_ne l hx]; exact hd⟩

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

/-- The operands an aggregate's definition uses (that must stay as they are as long as it is read). -/
def AggDef.ops : AggDef → List Operand
  | .make _ args => args.filterMap AggArg.operand?
  | .ext _ src _ => [.var src]
  | .load .. => []
  | .phi _ => []

/-- An aggregate `a` in scope: bound to an aggregate that fits its type.  An `agg.make`'s is its
    operands' values now (an aggregate operand is another such result, `zero.T` is the zero value),
    and the operands were in scope where it is defined; an `extract_value`'s is the field of the
    aggregate it reads, which is still there; a load's is what the `mload` read. -/
def VirtAt (c : H.Ctx) (f : HFunc) (e : HEnv) (a : Nat) : AggDef → Prop
  | .make T args => ∃ vs ba ka, e[a]? = some (.agg vs) ∧ args.mapM (H.evalAggArg c e) = some vs ∧
      (H.Val.agg vs).fitsIn c.structs T = true ∧ StmtAt f.skel ba ka a ∧
      ∀ o ∈ args.filterMap AggArg.operand?, ∀ x, o = .var x → DomAt f.skel f.dom ba ka x
  | .ext T src j => ∃ vs ba ka fs, e[a]? = some (.agg vs) ∧
      (H.Val.agg vs).fitsIn c.structs T = true ∧ StmtAt f.skel ba ka a ∧
      DomAt f.skel f.dom ba ka src ∧ e[src]? = some (.agg fs) ∧ fs[j]? = some (.agg vs)
  | .load T _ => ∃ vs ba ka, e[a]? = some (.agg vs) ∧
      (H.Val.agg vs).fitsIn c.structs T = true ∧ StmtAt f.skel ba ka a
  | .phi T => ∃ vs ba, e[a]? = some (.agg vs) ∧ (H.Val.agg vs).fitsIn c.structs T = true ∧
      PhiAt f.skel ba a

/-- Its slot holds the cells of the leaves of values related to its leaves. -/
abbrev ContAt (w : InjW) (e' e : HEnv) (st' : H.State) (a sl : Nat) : Prop :=
  ∃ b' us' v, e'[sl]? = some (.ptr b' 0) ∧ e[a]? = some v ∧ ValsRel w.inj us' v.leaves ∧
    ∀ k (hk : k < us'.length), st'.cellsAt b' (32 * k) 32 = us'[k].cells

/-- The output has loaded the leaves of the aggregate `r` the input has loaded: the load of leaf
    `idx` is bound to a value related to it. -/
abbrev SnapAt (w : InjW) (e' e : HEnv) (r : Nat) (pairs : List (Nat × Nat)) : Prop :=
  ∃ v, e[r]? = some v ∧ ∀ idx l, (idx, l) ∈ pairs →
    ∃ v' vl, e'[l]? = some v' ∧ v.leaves[idx]? = some vl ∧ ValRel w.inj v' vl

/-- The ids at which the output's environment is related to the input's whatever the point: all
    but those renamed to the snapshot load of a leaf of a loaded aggregate (which the output binds
    before the input defines them). -/
def keys0 (f : HFunc) (m : LegMap) : List Nat :=
  f.ids.filter fun x => !(m.views.map (·.1)).contains x

theorem mem_keys0 {f : HFunc} {m : LegMap} {x : Nat} :
    x ∈ keys0 f m ↔ x ∈ f.ids ∧ x ∉ m.views.map (·.1) := by
  simp [keys0]

/-- The simulation invariant at the point before statement `k` of block `b`. -/
structure Inv (c : H.Ctx) (f : HFunc) (m : LegMap) (w : InjW) (b k : Nat) (e' e : HEnv)
    (st' st : H.State) : Prop where
  stw : StRelW w st' st
  env : EnvM (keys0 f m) m.rn w.inj e' e
  viewV : ∀ x l, m.views.lookup x = some l → DomAt f.skel f.dom b k x →
    ∀ v', e'[l]? = some v' → ∃ v, e[x]? = some v ∧ ValRel w.inj v' v
  noAgg : NoAgg ((aggDefs f).map (·.1)) e'
  pt : PointInv f c.structs b k e
  slots : SlotsOk c.structs m w st' e'
  virt : ∀ a d, (aggDefs f).lookup a = some d → DomAt f.skel f.dom b k a → VirtAt c f e a d
  cont : ∀ a d sl, (aggDefs f).lookup a = some d → m.slotOf.lookup a = some sl →
    DomAt f.skel f.dom b k a → ContAt w e' e st' a sl
  snap : ∀ r T addr pairs, (aggDefs f).lookup r = some (.load T addr) →
    m.snaps.lookup r = some pairs → DomAt f.skel f.dom b k r → SnapAt w e' e r pairs
  reach : (f.dom.reach.find? b).isSome = true
  /-- The tree ancestors of the block are reachable too, so what they define is in scope as the
      checked strict SSA says. -/
  anc : ∀ d, f.dom.Anc d b → (f.dom.reach.find? d).isSome = true

/-! ## Facts about the function -/

theorem uniqueDefs_ofW {f : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true) : UniqueDefs f.skel :=
  UniqueDefs.of_ssa (hPreWith_ssa hP)

theorem uniqueDefs_of {f : HFunc} (hP : hPre f = true) : UniqueDefs f.skel :=
  uniqueDefs_ofW hP

theorem stmtAt_of_hblock {f : HFunc} {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {x : Nat}
    (hx : x ∈ s.dsts.map (·.1)) : StmtAt f.skel b k x :=
  ⟨blk.skel, ⟨s.dsts, s.inst.skel⟩, by rw [skel_block?, hb]; rfl, by simp [H.HBlock.skel, hs], hx⟩

theorem root_ancW {f : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true) :
    ∃ e, T.idom.find? e = none ∧ T.Anc e b := by
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  obtain ⟨e, he⟩ : ∃ e, f.skel.blocks.head? = some e := by
    cases hh : f.skel.blocks with
    | nil => rw [hh] at hmem; simp at hmem
    | cons e es => exact ⟨e, rfl⟩
  obtain ⟨_, hroot⟩ := Steps.DomTree.valid_entry (hPreWith_valid hP) he
  have hr' : (T.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  refine ⟨e.id, hroot, ?_⟩
  have := Steps.DomTree.valid_root (hPreWith_valid hP) he hmem hr'
  simpa [H.HBlock.skel, hid] using this

theorem root_anc {f : HFunc} (hP : hPre f = true) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∃ e, f.dom.idom.find? e = none ∧ f.dom.Anc e b :=
  root_ancW hP hb hr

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
    (h : (aggDefs f).lookup a = some d) (hnp : ∀ T, d ≠ .phi T) :
    ∃ ba ka, StmtAt f.skel ba ka a := by
  obtain ⟨blk, hblk, k, s, hk, hd⟩ := aggDefs_mem (Steps.mem_of_lookup h) hnp
  have hdsts : a ∈ s.dsts.map (·.1) := by
    rcases hd with ⟨T, args, -, rfl⟩ | ⟨τ, src, j, -, rfl, -⟩ | ⟨T, addr, -, rfl, -⟩ <;> simp
  refine ⟨blk.id, k, blk.skel, ⟨s.dsts, s.inst.skel⟩, ?_, ?_, by simpa using hdsts⟩
  · exact find?_of_nodup_mem (fun b : Block => b.id) (hPre_ids hP)
      (x := blk.skel) (List.mem_map_of_mem hblk)
  · simp [H.HBlock.skel, hk]

/-- An aggregate phi of the table is a phi of a block of the function. -/
theorem aggDefs_phiAt {f : HFunc} (hP : hPre f = true) {a : Nat} {T : Ty}
    (h : (aggDefs f).lookup a = some (.phi T)) : ∃ ba, PhiAt f.skel ba a := by
  obtain ⟨blk, hblk, φ, hφ, hd, -, -⟩ := aggDefs_phi (Steps.mem_of_lookup h)
  refine ⟨blk.id, blk.skel, ?_, ?_⟩
  · exact find?_of_nodup_mem (fun b : Block => b.id) (hPre_ids hP)
      (x := blk.skel) (List.mem_map_of_mem hblk)
  · exact List.mem_map.mpr ⟨φ, by simpa [H.HBlock.skel] using hφ, hd⟩

/-- No aggregate of the table is in scope at the first point of the entry block. -/
theorem aggDefs_not_domAt_entry {f : HFunc} (hP : hPre f = true) {e : Nat} {eb : HBlock}
    (hroot : f.dom.idom.find? e = none) (hb : f.block? e = some eb) (hnp : eb.phis = [])
    {a : Nat} {d : AggDef} (h : (aggDefs f).lookup a = some d) :
    ¬ DomAt f.skel f.dom e 0 a := by
  by_cases hd : ∀ T, d ≠ .phi T
  · obtain ⟨ba, ka, hSa⟩ := aggDefs_stmtAt hP h hd
    exact no_domAt_entry (uniqueDefs_of hP) hroot hSa
  · obtain ⟨T, rfl⟩ : ∃ T, d = .phi T := by
      by_contra hh
      exact hd fun T hT => hh ⟨T, hT⟩
    obtain ⟨ba, hPh⟩ := aggDefs_phiAt hP h
    refine no_domAt_entry_phi (uniqueDefs_of hP) hroot hPh (blke := eb.skel) ?_ ?_
    · rw [skel_block?, hb]; rfl
    · simp [H.HBlock.skel, hnp]

/-- Witness-parameterized `domAt_trans` using an explicit validated dominator tree `T`. -/
theorem domAt_transW {f : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {b k ba ka by' ky a y : Nat}
    (hreach : (T.reach.find? b).isSome = true) {blk : HBlock} (hb : f.block? b = some blk)
    (hSa : StmtAt f.skel ba ka a) (hSy : StmtAt f.skel by' ky y)
    (hy : DomAt f.skel T ba ka y) (ha : DomAt f.skel T b k a) : DomAt f.skel T b k y := by
  have hU := uniqueDefs_ofW hP
  obtain ⟨e₀, hroot, hre⟩ := root_ancW hP hb hreach
  exact (domAt_stmt hU hSy).mpr (Before.trans hroot hre ((domAt_stmt hU hSy).mp hy)
    ((domAt_stmt hU hSa).mp ha))

/-- What is in scope where an aggregate is defined is in scope wherever the aggregate is. -/
theorem domAt_trans {f : HFunc} (hP : hPre f = true) {b k ba ka by' ky a y : Nat}
    (hreach : (f.dom.reach.find? b).isSome = true) {blk : HBlock} (hb : f.block? b = some blk)
    (hSa : StmtAt f.skel ba ka a) (hSy : StmtAt f.skel by' ky y)
    (hy : DomAt f.skel f.dom ba ka y) (ha : DomAt f.skel f.dom b k a) : DomAt f.skel f.dom b k y :=
  domAt_transW hP hreach hb hSa hSy hy ha

theorem ops_domAtW {f : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true) {s : HStmt}
    (hs : blk.body[k]? = some s) :
    ∀ o ∈ s.inst.args, ∀ x, o = .var x → DomAt f.skel T b k x := by
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  have hr' : (T.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  obtain ⟨_, hbody, _⟩ := Steps.ssa_block (hPreWith_ssa hP) hmem hr'
  intro o ho x hox
  subst hox
  have hs' : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  have hu := hbody k _ hs' (.var x) ho
  have := Steps.useOkE_sound_of_check (hPreWith_ids hP) (Steps.ssa_euler (hPreWith_ssa hP)) hu
  rw [show blk.skel.id = b from hid] at this
  exact this

/-- The operands a statement of the input uses are in scope where it is. -/
theorem ops_domAt {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {s : HStmt}
    (hs : blk.body[k]? = some s) :
    ∀ o ∈ s.inst.args, ∀ x, o = .var x → DomAt f.skel f.dom b k x :=
  ops_domAtW hP hb hr hs

theorem HTerm.ops_eq_args (t : HTerm) : t.ops = t.args := by
  cases t <;> simp [HTerm.ops, HTerm.args, HTerm.skel, Term.args]

theorem term_ops_domAtW {f : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true) :
    ∀ o ∈ blk.term.ops, ∀ x, o = .var x → DomAt f.skel T b blk.body.length x := by
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  have hr' : (T.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  obtain ⟨_, _, hterm⟩ := Steps.ssa_block (hPreWith_ssa hP) hmem hr'
  intro o ho x hox
  subst hox
  rw [HTerm.ops_eq_args] at ho
  have hu := hterm (.var x) ho
  have := Steps.useOkE_sound_of_check (hPreWith_ids hP) (Steps.ssa_euler (hPreWith_ssa hP)) hu
  rw [show blk.skel.id = b from hid] at this
  have hl : blk.skel.body.length = blk.body.length := by simp [H.HBlock.skel]
  rw [hl] at this
  exact this

/-- The operands the terminator of a reachable block reads are in scope at its end. -/
theorem term_ops_domAt {f : HFunc} (hP : hPre f = true) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ o ∈ blk.term.ops, ∀ x, o = .var x → DomAt f.skel f.dom b blk.body.length x :=
  term_ops_domAtW hP hb hr

theorem domAt_endW {f : HFunc} {T : Steps.DomTree} {pb : Nat} {pblk : HBlock} (hpb : f.block? pb = some pblk)
    {x d : Nat} (hanc : T.Anc d pb) (hdef : Fe.Sonatina.Steps.DefinedIn f.skel d x) :
    DomAt f.skel T pb pblk.body.length x := by
  by_cases hd : d = pb
  · subst hd
    obtain ⟨blk', hblk', hx⟩ := hdef
    have hbs : f.skel.block? d = some pblk.skel := by rw [skel_block?, hpb]; rfl
    rw [hbs] at hblk'
    cases hblk'
    refine Or.inr (Or.inl ⟨pblk.skel, hbs, ?_⟩)
    rcases hx with hx | ⟨s, hs, hxs⟩
    · exact Or.inl hx
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
      have hl : pblk.skel.body.length = pblk.body.length := by simp [H.HBlock.skel]
      exact Or.inr ⟨j, hl ▸ (List.getElem?_eq_some_iff.mp hj).1, s, hj, hxs⟩
  · exact Or.inr (Or.inr ⟨d, hd, hanc, hdef⟩)

/-- What a block defines, at an ancestor-or-self, is in scope at the end of the block. -/
theorem domAt_end {f : HFunc} {pb : Nat} {pblk : HBlock} (hpb : f.block? pb = some pblk)
    {x d : Nat} (hanc : f.dom.Anc d pb) (hdef : Fe.Sonatina.Steps.DefinedIn f.skel d x) :
    DomAt f.skel f.dom pb pblk.body.length x :=
  domAt_endW hpb hanc hdef

theorem HInst.ops_eq_args (i : HInst) : i.ops = i.args := by
  cases i <;> simp [HInst.ops, HInst.args, HInst.skel, Inst.args]

/-- What the invariant says of an aggregate in scope: its value, an aggregate that fits its type. -/
theorem virt_agg {c : H.Ctx} {f : HFunc} {e : HEnv} {a : Nat} {d : AggDef}
    (h : VirtAt c f e a d) :
    ∃ vs, e[a]? = some (.agg vs) ∧ (H.Val.agg vs).fitsIn c.structs d.ty = true := by
  cases d with
  | make T args =>
    obtain ⟨vs, -, -, hea, -, hfit, -⟩ := h
    exact ⟨vs, hea, hfit⟩
  | ext T s' j' =>
    obtain ⟨vs, -, -, -, hea, hfit, -⟩ := h
    exact ⟨vs, hea, hfit⟩
  | load T addr =>
    obtain ⟨vs, -, -, hea, hfit, -⟩ := h
    exact ⟨vs, hea, hfit⟩
  | phi T =>
    obtain ⟨vs, -, hea, hfit, -⟩ := h
    exact ⟨vs, hea, hfit⟩

theorem Operand.eq_var_of_mem_ids {o : Operand} {y : Nat} (h : y ∈ o.ids) : o = .var y := by
  cases o with
  | var z =>
    have : y = z := by simpa [Operand.ids] using h
    rw [this]
  | imm b n => simp [Operand.ids] at h

/-- A result of a statement of the function is defined at a point. -/
theorem stmtAt_of_mem {f : HFunc} (hP : hPre f = true) {blk : HBlock} (hblk : blk ∈ f.blocks)
    {s : HStmt} (hs : s ∈ blk.body) {x : Nat} (hx : x ∈ s.dsts.map (·.1)) :
    ∃ ba ka, StmtAt f.skel ba ka x := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
  refine ⟨blk.id, k, blk.skel, ⟨s.dsts, s.inst.skel⟩, ?_, ?_, by simpa using hx⟩
  · exact find?_of_nodup_mem (fun b : Block => b.id) (hPre_ids hP)
      (x := blk.skel) (List.mem_map_of_mem hblk)
  · simp [H.HBlock.skel, hk]

theorem Spec.views_stmtAt {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap}
    {geps lds : List Nat} (G : Spec structs f f' m geps lds) {y : Nat}
    (hy : y ∈ m.views.map (·.1)) : ∃ ba ka, StmtAt f.skel ba ka y := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  obtain ⟨blk, hblk, s, hs, τ, a, j, rt, fl, cnt, pairs, idx, hcl, -⟩ := G.views_spec p hp
  have := classify_extract hcl
  exact stmtAt_of_mem G.hP hblk hs (by rw [this]; simp)

/-- The operands a block's phis take from a reachable predecessor are in scope at its end. -/
theorem phi_ops_domAt {f : HFunc} (hP : hPre f = true) {pb b : Nat} {pblk blk : HBlock}
    (hpb : f.block? pb = some pblk) (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hpr : (f.dom.reach.find? pb).isSome = true) :
    ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, q.2 = pb → ∀ x ∈ q.1.ids,
      DomAt f.skel f.dom pb pblk.body.length x := by
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  have hr' : (f.dom.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  obtain ⟨hphis, -, -⟩ := Steps.ssa_block (hPre_ssa hP) hmem hr'
  intro φ hφ q hq hq2 x hx
  have hov := Operand.eq_var_of_mem_ids hx
  have hu := hphis φ hφ q hq (by rw [hq2]; exact hpr)
  rw [hov] at hu
  rcases Steps.phiUseOkE_sound_of_check (hPre_ids hP) (Steps.ssa_euler (hPre_ssa hP)) hu with hv | ⟨d, hanc, hdef⟩
  · exact Or.inl hv
  · rw [hq2] at hanc
    exact domAt_end hpb hanc hdef

theorem Spec.views_ren {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap}
    {geps lds : List Nat} (G : Spec structs f f' m geps lds) {x : Nat}
    (hx : x ∈ m.views.map (·.1)) : m.ren.lookup x = none :=
  S11a.lookup_eq_none (fun p hp hpx =>
    (List.nodup_append.mp G.views_nodup).2.2 p.1
      (List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) hp)) x hx hpx)

/-- The output's values of ids of the input that are in scope are related to the input's, read through
    the renaming. -/
theorem Inv.envOps {structs : List (String × List Ty)} {c : H.Ctx} {f f' : HFunc} {m : LegMap}
    {geps lds : List Nat} (G : Spec structs f f' m geps lds) {w : InjW} {b k : Nat}
    {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st) {keys : List Nat}
    (hk : ∀ x ∈ keys, x ∈ f.ids ∧ (x ∈ m.views.map (·.1) → DomAt f.skel f.dom b k x)) :
    EnvM keys m.rn w.inj e' e := by
  intro x hx v' hv'
  obtain ⟨hxf, hxd⟩ := hk x hx
  by_cases hxv : x ∈ m.views.map (·.1)
  · obtain ⟨l, hl⟩ := lookup_keys hxv
    rw [LegMap.rn_views (G.views_ren hxv) hl] at hv'
    exact hinv.viewV x l hl (hxd hxv) v' hv'
  · exact hinv.env x (mem_keys0.mpr ⟨hxf, hxv⟩) v' hv'

/-- The output's values of the operands a statement reads are related to the input's. -/
theorem Inv.envStmt {structs : List (String × List Ty)} {c : H.Ctx} {f f' : HFunc} {m : LegMap}
    {geps lds : List Nat} (G : Spec structs f f' m geps lds) {w : InjW} {b k : Nat}
    {e' e : HEnv} {st' st : H.State} (hinv : Inv c f m w b k e' e st' st) {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) :
    EnvM (s.inst.ops.flatMap Operand.ids) m.rn w.inj e' e := by
  have hbi := Cfg.HFunc.blockIn (List.mem_of_find?_eq_some hb)
  have hsmem := List.mem_of_getElem? hs
  refine hinv.envOps G fun x hx => ?_
  obtain ⟨o, ho, hxo⟩ := List.mem_flatMap.mp hx
  refine ⟨hbi.ops s hsmem o ho x hxo, fun _ => ?_⟩
  have hov := Operand.eq_var_of_mem_ids hxo
  exact ops_domAt G.hP hb hinv.reach hs o (by rw [← HInst.ops_eq_args]; exact ho) x hov

/-- The output's values of the operands the terminator reads are related to the input's. -/
theorem Inv.envTerm {structs : List (String × List Ty)} {c : H.Ctx} {f f' : HFunc} {m : LegMap}
    {geps lds : List Nat} (G : Spec structs f f' m geps lds) {w : InjW} {b : Nat}
    {e' e : HEnv} {st' st : H.State} {blk : HBlock} (hb : f.block? b = some blk)
    (hinv : Inv c f m w b blk.body.length e' e st' st) :
    EnvM (blk.term.ops.flatMap Operand.ids) m.rn w.inj e' e := by
  have hbi := Cfg.HFunc.blockIn (List.mem_of_find?_eq_some hb)
  refine hinv.envOps G fun x hx => ?_
  obtain ⟨o, ho, hxo⟩ := List.mem_flatMap.mp hx
  exact ⟨hbi.term o ho x hxo, fun _ => term_ops_domAt G.hP hb hinv.reach o ho x
    (Operand.eq_var_of_mem_ids hxo)⟩

/-! ## Carrying the invariant over a statement -/

/-- The input's statement `k` of block `b` has run: `e₁` binds its results (`hB`), the output has
    run its window (`env`, `slots`, `hsl`, `hcellsOld`, `hX`: it rebinds no snapshot load but those
    of `Y`), the worlds extend, and `hnewv`, `hnewc`, `hnewal`, `hnewsnap` give the facts of an
    aggregate or a renamed `extract_value` the statement defines. -/
theorem inv_next {structs : List (String × List Ty)} {c : H.Ctx} {f f' : HFunc} {m : LegMap}
    {geps lds : List Nat} (G : Spec structs f f' m geps lds) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    {w w₁ : InjW} {e' e e₁' e₁ : HEnv} {st' st st₁' st₁ : H.State}
    (hinv : Inv c f m w b k e' e st' st) (hle : InjW.le w w₁) (stw : StRelW w₁ st₁' st₁)
    (env : EnvM (keys0 f m) m.rn w₁.inj e₁' e₁)
    (noAgg : NoAgg ((aggDefs f).map (·.1)) e₁') (pt : PointInv f c.structs b (k + 1) e₁)
    (slots : SlotsOk c.structs m w₁ st₁' e₁')
    (hB : ∀ x, x ∉ s.dsts.map (·.1) → e₁[x]? = e[x]?)
    (hsl : ∀ p ∈ m.slots, e₁'[p.1]? = e'[p.1]?)
    (hcellsOld : ∀ a₂ d₂ sl₂ b₂', (aggDefs f).lookup a₂ = some d₂ →
      m.slotOf.lookup a₂ = some sl₂ → DomAt f.skel f.dom b k a₂ →
      e'[sl₂]? = some (.ptr b₂' 0) → st₁'.blocks[b₂']? = st'.blocks[b₂']?)
    (Y : List Nat) (hX : ∀ l ∈ m.snapIds, l ∉ Y → e₁'[l]? = e'[l]?)
    (hYviews : ∀ x l, m.views.lookup x = some l → l ∈ Y → ¬ DomAt f.skel f.dom b (k + 1) x)
    (hYsnaps : ∀ r pairs, m.snaps.lookup r = some pairs → DomAt f.skel f.dom b k r →
      ∀ p ∈ pairs, p.2 ∉ Y)
    (hnewv : ∀ a d, (aggDefs f).lookup a = some d → DomAt f.skel f.dom b (k + 1) a →
      a ∈ s.dsts.map (·.1) → VirtAt c f e₁ a d)
    (hnewc : ∀ a d sl, (aggDefs f).lookup a = some d → m.slotOf.lookup a = some sl →
      DomAt f.skel f.dom b (k + 1) a → a ∈ s.dsts.map (·.1) → ContAt w₁ e₁' e₁ st₁' a sl)
    (hnewal : ∀ x l, m.views.lookup x = some l → DomAt f.skel f.dom b (k + 1) x →
      x ∈ s.dsts.map (·.1) → ∀ v', e₁'[l]? = some v' → ∃ v, e₁[x]? = some v ∧ ValRel w₁.inj v' v)
    (hnewsnap : ∀ r T addr pairs, (aggDefs f).lookup r = some (.load T addr) →
      m.snaps.lookup r = some pairs → DomAt f.skel f.dom b (k + 1) r →
      r ∈ s.dsts.map (·.1) → SnapAt w₁ e₁' e₁ r pairs) :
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
    | load T addr => intro o ho; simp [AggDef.ops] at ho
    | phi T => intro o ho; simp [AggDef.ops] at ho
    | ext T src j =>
      obtain ⟨vs, ba, ka, fs, -, -, hSa, hdsrc, -, -⟩ := hinv.virt a (.ext T src j) hlk hdom
      intro o ho x hx hxB
      have hxo : o = .var src := by simpa [AggDef.ops] using ho
      have hxs : x = src := by simpa [hxo, Operand.ids] using hx
      subst hxs
      exact no_clobber_stmt hU hroot hre hSa (stmtAt_of_hblock hb hs hxB) hdom hdsrc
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
  refine ⟨stw, env, ?_, noAgg, pt, slots, ?_, ?_, ?_, hinv.reach, hinv.anc⟩
  · intro x l hl hdom v' hv'
    rcases domAt_succ hbs hss hdom with hd | hn
    · have hxB : x ∉ s.dsts.map (·.1) := fun hm =>
        Before.irrefl ((domAt_stmt hU (stmtAt_of_hblock hb hs hm)).mp hd)
      have hlY : l ∉ Y := fun hy => hYviews x l hl hy hdom
      have hlm : l ∈ m.snapIds := G.views_snap (x, l) (Steps.mem_of_lookup hl)
      rw [hX l hlm hlY] at hv'
      obtain ⟨v, hv, hr⟩ := hinv.viewV x l hl hd v' hv'
      exact ⟨v, by rw [hB x hxB]; exact hv, hr.mono hle.inj⟩
    · exact hnewal x l hl hdom hn v' hv'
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
        obtain ⟨vs, ba, ka, fs, hea, hfit, hSa, hdsrc, hes, hfsj⟩ := hv
        refine ⟨vs, ba, ka, fs, by rw [hB a haB]; exact hea, hfit, hSa, hdsrc, ?_, hfsj⟩
        rw [hB src (hoB (.var src) (by simp [AggDef.ops]) src (by simp [Operand.ids]))]
        exact hes
      | load T addr =>
        obtain ⟨vs, ba, ka, hea, hfit, hSa⟩ := hv
        exact ⟨vs, ba, ka, by rw [hB a haB]; exact hea, hfit, hSa⟩
      | phi T =>
        obtain ⟨vs, ba, hea, hfit, hPa⟩ := hv
        exact ⟨vs, ba, by rw [hB a haB]; exact hea, hfit, hPa⟩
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
  · intro r T addr pairs hlk hsn hdom
    rcases domAt_succ hbs hss hdom with hd | hn
    · obtain ⟨haB, -⟩ := hold r (.load T addr) hlk hd
      obtain ⟨v, hv, hl⟩ := hinv.snap r T addr pairs hlk hsn hd
      refine ⟨v, by rw [hB r haB]; exact hv, fun idx l hmem => ?_⟩
      obtain ⟨v', vl, hv', hvl, hr⟩ := hl idx l hmem
      have hlY : l ∉ Y := hYsnaps r pairs hsn hd (idx, l) hmem
      have hlm : l ∈ m.snapIds := by
        simp only [LegMap.snapIds, List.mem_flatMap]
        exact ⟨(r, pairs), Steps.mem_of_lookup hsn, List.mem_map.mpr ⟨(idx, l), hmem, rfl⟩⟩
      exact ⟨v', vl, by rw [hX l hlm hlY]; exact hv', hvl, hr.mono hle.inj⟩
    · exact hnewsnap r T addr pairs hlk hsn hdom hn

/-- `inv_next` for a window that rebinds no snapshot load. -/
theorem inv_next0 {structs : List (String × List Ty)} {c : H.Ctx} {f f' : HFunc} {m : LegMap}
    {geps lds : List Nat} (G : Spec structs f f' m geps lds) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    {w w₁ : InjW} {e' e e₁' e₁ : HEnv} {st' st st₁' st₁ : H.State}
    (hinv : Inv c f m w b k e' e st' st) (hle : InjW.le w w₁) (stw : StRelW w₁ st₁' st₁)
    (env : EnvM (keys0 f m) m.rn w₁.inj e₁' e₁)
    (noAgg : NoAgg ((aggDefs f).map (·.1)) e₁') (pt : PointInv f c.structs b (k + 1) e₁)
    (slots : SlotsOk c.structs m w₁ st₁' e₁')
    (hB : ∀ x, x ∉ s.dsts.map (·.1) → e₁[x]? = e[x]?)
    (hsl : ∀ p ∈ m.slots, e₁'[p.1]? = e'[p.1]?)
    (hcellsOld : ∀ a₂ d₂ sl₂ b₂', (aggDefs f).lookup a₂ = some d₂ →
      m.slotOf.lookup a₂ = some sl₂ → DomAt f.skel f.dom b k a₂ →
      e'[sl₂]? = some (.ptr b₂' 0) → st₁'.blocks[b₂']? = st'.blocks[b₂']?)
    (hX : ∀ l ∈ m.snapIds, e₁'[l]? = e'[l]?)
    (hnewv : ∀ a d, (aggDefs f).lookup a = some d → DomAt f.skel f.dom b (k + 1) a →
      a ∈ s.dsts.map (·.1) → VirtAt c f e₁ a d)
    (hnewc : ∀ a d sl, (aggDefs f).lookup a = some d → m.slotOf.lookup a = some sl →
      DomAt f.skel f.dom b (k + 1) a → a ∈ s.dsts.map (·.1) → ContAt w₁ e₁' e₁ st₁' a sl)
    (hnewal : ∀ x l, m.views.lookup x = some l → DomAt f.skel f.dom b (k + 1) x →
      x ∈ s.dsts.map (·.1) → ∀ v', e₁'[l]? = some v' → ∃ v, e₁[x]? = some v ∧ ValRel w₁.inj v' v)
    (hnewsnap : ∀ r T addr pairs, (aggDefs f).lookup r = some (.load T addr) →
      m.snaps.lookup r = some pairs → DomAt f.skel f.dom b (k + 1) r →
      r ∈ s.dsts.map (·.1) → SnapAt w₁ e₁' e₁ r pairs) :
    Inv c f m w₁ b (k + 1) e₁' e₁ st₁' st₁ :=
  inv_next G hb hs hinv hle stw env noAgg pt slots hB hsl hcellsOld [] (fun l hl _ => hX l hl)
    (fun _ _ _ hy => by simp at hy) (fun _ _ _ _ _ => by simp) hnewv hnewc hnewal hnewsnap

end Fe.Sonatina.Stage3.Place.MemLeg
