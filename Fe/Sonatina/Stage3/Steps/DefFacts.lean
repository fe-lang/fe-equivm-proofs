import Fe.Sonatina.Stage3.Steps.MemLegBlock
import Fe.Sonatina.Stage3.Steps.MemLegLoad
import Fe.Sonatina.Stage3.Steps.MemLegMake
import Fe.Sonatina.Cfg.DomPhi
import Fe.Sonatina.Cfg.PtrValid

/-!
# Definition facts at a dominated point (`s3/aggcomb`, tier 0)

A pass that reads the value of a variable off its definition (`aggregate_combine`: an `extract_value` of an `agg.make` is a field of
the make; `scalar_canonicalize`: `sar (shl x k) k` is a sign extension) needs the definition's fact at the point of the use, not
where it was made: the value the definition gives *now*.  A statement whose value depends on the environment only through its
operands gives the same value wherever its operands still hold their values, and strict SSA says they do while its result is in
scope (`DomFacts.no_clobber_*`).

A `DefSpec` names the statements it speaks of (`supp`), the value one gives at an environment and a state (`val`), and what has to
hold of them: a supported statement defines one value, its run gives `val` at the state it runs in (in an environment with the
spec's fact `Q`: `True` for a pure statement, `EnvFits` for a cast, whose value reads the width of its operand), `val` reads the
environment only at the operands, and `val` is the same at every later state of a run where the environment is valid (`stab`: the
word of a pointer into an existing block does not change, `State.Ext`).  A spec whose value reads no state (`AggAlias.makeSpec`,
`CastAlias.castSpec`, `LicmHoist.hoistSpec`, `SccpAlias.zextSpec`, `SccpAlias.sextSpec`) ignores the state, and its `stab` is `rfl`.
`DefPoint S f b k e st` is the fact at the point before statement `k` of block `b`: each supported statement of `f` whose result
is in scope has its operands in scope where it is and its result, bound, is its `val` at `e` and `st`.  `defPoint_zero`,
`defPoint_succ` and `defPoint_edge` carry it through a block entry, a statement and a block end at one state, as
`KbAlias.alias_zero`, `alias_succ` and `alias_edge` carry the aliases; `defPoint_stab` carries it to a later state.
-/

namespace Fe.Sonatina.Stage3.Place.DefFacts

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn)
open Fe.Sonatina.Stage3.Place.MemLeg

/-- The statements a fact is about, and the value each gives. -/
structure DefSpec (c : H.Ctx) where
  /-- The statements the spec speaks of. -/
  supp : HStmt → Bool
  /-- The value a statement gives at an environment and a state. -/
  val : HStmt → HEnv → H.State → Option H.Val
  /-- What the spec needs of the environment a statement runs in (a fact a run keeps true, such as `EnvFits`); `True` for a spec
      that needs none.  Only `run` reads it. -/
  Q : HEnv → Prop
  /-- A supported statement defines one value. -/
  single : ∀ {s}, supp s = true → ∃ t ty, s.dsts = [(t, ty)]
  /-- A supported statement that gives values, in an environment with the fact `Q`, gives its `val` at the state it runs in. -/
  run : ∀ {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val},
    supp s = true → Q e → HStep c I e st s (.ok vals st') → ∃ w, val s e st = some w ∧ vals = [w]
  /-- `val` reads the environment at the operands only. -/
  agree : ∀ {s : HStmt} {e e' : HEnv} {st : H.State}, supp s = true →
    (∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, e'[x]? = e[x]?) → val s e' st = val s e st
  /-- `val` is the same at a later state of a run, where the environment is valid. -/
  stab : ∀ {s : HStmt} {e : HEnv} {st st₁ : H.State}, supp s = true → EnvValid st.blocks.size e → st.Ext st₁ →
    val s e st₁ = val s e st

variable {c : H.Ctx} {S : DefSpec c} {f : HFunc}

/-- At the point before statement `k` of block `b` (before the terminator for `k` the statement count): each supported
    statement `s` at `(ba, ka)` whose result `t` is in scope has its operands in scope at `(ba, ka)`, and `t` is bound to
    the value `s` gives at `e` and `st`. -/
def DefPoint (S : DefSpec c) (f : HFunc) (b k : Nat) (e : HEnv) (st : H.State) : Prop :=
  ∀ ba ka blk s, f.block? ba = some blk → blk.body[ka]? = some s → S.supp s = true →
    ∀ t ∈ s.dsts.map (·.1), DomAt f.skel f.dom b k t →
      (∀ o ∈ s.inst.ops, ∀ x, o = .var x → DomAt f.skel f.dom ba ka x) ∧
      ∃ w, e[t]? = some w ∧ S.val s e st = some w

/-- On entering a block from `prev` (before its phis): the same for the statements of an ancestor-or-self of `prev`. -/
def DefBlk (S : DefSpec c) (f : HFunc) (e : HEnv) (st : H.State) (prev : Option Nat) : Prop :=
  ∀ p, prev = some p → ∀ ba ka blk s, f.block? ba = some blk → blk.body[ka]? = some s → S.supp s = true →
    f.dom.Anc ba p → ∀ t ∈ s.dsts.map (·.1),
      (∀ o ∈ s.inst.ops, ∀ x, o = .var x → DomAt f.skel f.dom ba ka x) ∧
      ∃ w, e[t]? = some w ∧ S.val s e st = some w

theorem bindVals_single {structs : List (String × List Ty)} {e e₁ : HEnv} {d : Nat × Ty} {v : H.Val}
    (h : H.bindVals structs e [d] [v] = some e₁) : e₁ = e.insert d.1 v := by
  obtain ⟨-, h'⟩ := bindVals_cons h
  simp [H.bindVals] at h'
  exact h'.symm

theorem stmtAt_definedIn {F : Func} {b k v : Nat} (h : StmtAt F b k v) : DefinedIn F b v := by
  obtain ⟨blk, s, hb, hs, hv⟩ := h
  exact ⟨blk, hb, Or.inr ⟨s, List.mem_of_getElem? hs, hv⟩⟩

/-- Entering a block: the point before its first statement. -/
theorem defPoint_zero (hP : hPre f = true) {structs : List (String × List Ty)} {env env₁ : HEnv} {st : H.State}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInv f structs env prev b) (hd : DefBlk S f env st prev)
    (he : H.enter structs env prev blk = some env₁) : DefPoint S f b 0 env₁ st := by
  intro ba ka bk s hbl hs hsupp t ht hdom
  have hU := uniqueDefs_of hP
  have hSt : StmtAt f.skel ba ka t := stmtAt_of_hblock hbl hs ht
  rcases (domAt_stmt hU hSt).mp hdom with ⟨-, hk⟩ | ⟨hne, hanc⟩
  · exact absurd hk (Nat.not_lt_zero _)
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hi.reach
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  obtain ⟨hopd, w, hw, hv⟩ : (∀ o ∈ s.inst.ops, ∀ x, o = .var x → DomAt f.skel f.dom ba ka x) ∧
      ∃ w, env[t]? = some w ∧ S.val s env st = some w := by
    obtain ⟨-, -, hprev⟩ := hi
    cases prev with
    | none =>
      simp only at hprev
      rcases hanc.inv with h | ⟨i, hi', _⟩
      · exact absurd h hne
      · rw [hprev] at hi'; cases hi'
    | some p =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      rcases Steps.DomTree.anc_of_edge (hPre_valid hP) hpr hedge hanc with h | hanc'
      · exact absurd h hne
      · exact hd p rfl ba ka bk s hbl hs hsupp hanc' t ht
  have hnp : ∀ y ∈ s.dsts.map (·.1), y ∉ blk.phis.map (·.dst) := fun y hy hyp => by
    obtain ⟨φ, hφ, hφv⟩ := List.mem_map.mp hyp
    exact (stmtAt_of_hblock hbl hs hy).not_phi hU hmem (φ := φ) (by simpa [H.HBlock.skel] using hφ) hφv
  have hopsn : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, env₁[x]? = env[x]? := by
    intro o ho x hx
    refine enter_get he x fun hxp => ?_
    exact no_clobber_phi hU hroot hre hbs (by simpa [H.HBlock.skel] using hxp) hSt hdom
      (hopd o ho x (Operand.eq_var_of_mem_ids hx))
  exact ⟨hopd, w, by rw [enter_get he t (hnp t ht)]; exact hw, by rw [S.agree hsupp hopsn]; exact hv⟩

/-- A statement of the block: from the point before it to the point after it. -/
theorem defPoint_succ (hP : hPre f = true) {structs : List (String × List Ty)} {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st : H.State} {vals : List H.Val} (hd : DefPoint S f b k e st)
    (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hnew : S.supp s = true → ∃ w, S.val s e st = some w ∧ vals = [w]) : DefPoint S f b (k + 1) e₁ st := by
  intro ba ka bk sa hbl hsa hsupp t ht hdom
  have hU := uniqueDefs_of hP
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
  have hSt : StmtAt f.skel ba ka t := stmtAt_of_hblock hbl hsa ht
  by_cases htm : t ∈ s.dsts.map (·.1)
  · -- the statement defines `t`: it is `sa`
    have hSs : StmtAt f.skel b k t := stmtAt_of_hblock hb hs htm
    obtain ⟨rfl, rfl⟩ := hSt.unique hU hSs
    have hbk : bk = blk := by rw [hb] at hbl; exact (Option.some.inj hbl).symm
    subst hbk
    have hsa' : sa = s := by rw [hs] at hsa; exact (Option.some.inj hsa).symm
    subst hsa'
    have hopd : ∀ o ∈ sa.inst.ops, ∀ x, o = .var x → DomAt f.skel f.dom ba ka x := fun o ho x hox =>
      ops_domAt hP hb hr hs o (by rw [← HInst.ops_eq_args]; exact ho) x hox
    refine ⟨hopd, ?_⟩
    obtain ⟨w, hw, rfl⟩ := hnew hsupp
    obtain ⟨t', ty, hty⟩ := S.single hsupp
    have ht' : t = t' := by simpa [hty] using htm
    subst ht'
    rw [hty] at hbv
    have he₁ := bindVals_single hbv
    have hopsn : ∀ o ∈ sa.inst.ops, ∀ x ∈ o.ids, e₁[x]? = e[x]? := fun o ho x hx => hframe x fun hxm =>
      Before.irrefl ((domAt_stmt hU (stmtAt_of_hblock hb hs hxm)).mp (hopd o ho x (Operand.eq_var_of_mem_ids hx)))
    exact ⟨w, by rw [he₁]; simp, by rw [S.agree hsupp hopsn]; exact hw⟩
  · have hd' : DomAt f.skel f.dom b k t := (domAt_succ hbs hss hdom).resolve_right htm
    obtain ⟨hopd, w, hw, hv⟩ := hd ba ka bk sa hbl hsa hsupp t ht hd'
    refine ⟨hopd, w, by rw [hframe t htm]; exact hw, ?_⟩
    have hopsn : ∀ o ∈ sa.inst.ops, ∀ x ∈ o.ids, e₁[x]? = e[x]? := fun o ho x hx => hframe x fun hxm =>
      no_clobber_stmt hU hroot hre hSt (stmtAt_of_hblock hb hs hxm) hd' (hopd o ho x (Operand.eq_var_of_mem_ids hx))
    rw [S.agree hsupp hopsn]
    exact hv

/-- A later state of a run, where the environment is valid: the values do not change (`DefSpec.stab`). -/
theorem defPoint_stab {b k : Nat} {e : HEnv} {st st₁ : H.State} (hd : DefPoint S f b k e st)
    (hV : EnvValid st.blocks.size e) (hext : st.Ext st₁) : DefPoint S f b k e st₁ := by
  intro ba ka bk s hbl hs hsupp t ht hdom
  obtain ⟨hopd, w, hw, hv⟩ := hd ba ka bk s hbl hs hsupp t ht hdom
  exact ⟨hopd, w, hw, by rw [S.stab hsupp hV hext]; exact hv⟩

/-- The end of a block: the entry condition of its successors. -/
theorem defPoint_edge {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) {e : HEnv} {st : H.State}
    (hd : DefPoint S f b blk.body.length e st) : DefBlk S f e st (some b) := by
  intro p hp ba ka bk s hbl hs hsupp hanc t ht
  cases hp
  exact hd ba ka bk s hbl hs hsupp t ht (domAt_end hb hanc (stmtAt_definedIn (stmtAt_of_hblock hbl hs ht)))

/-- Witness-parameterized `DefPoint` using an explicit validated dominator tree `T`. -/
def DefPointW (S : DefSpec c) (f : HFunc) (T : Steps.DomTree) (b k : Nat) (e : HEnv) (st : H.State) : Prop :=
  ∀ ba ka blk s, f.block? ba = some blk → blk.body[ka]? = some s → S.supp s = true →
    ∀ t ∈ s.dsts.map (·.1), DomAt f.skel T b k t →
      (∀ o ∈ s.inst.ops, ∀ x, o = .var x → DomAt f.skel T ba ka x) ∧
      ∃ w, e[t]? = some w ∧ S.val s e st = some w

/-- Witness-parameterized `DefBlk` using an explicit validated dominator tree `T`. -/
def DefBlkW (S : DefSpec c) (f : HFunc) (T : Steps.DomTree) (e : HEnv) (st : H.State) (prev : Option Nat) : Prop :=
  ∀ p, prev = some p → ∀ ba ka blk s, f.block? ba = some blk → blk.body[ka]? = some s → S.supp s = true →
    T.Anc ba p → ∀ t ∈ s.dsts.map (·.1),
      (∀ o ∈ s.inst.ops, ∀ x, o = .var x → DomAt f.skel T ba ka x) ∧
      ∃ w, e[t]? = some w ∧ S.val s e st = some w

/-- Witness-parameterized `defPoint_zero`. -/
theorem defPointW_zero {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {structs : List (String × List Ty)}
    {env env₁ : HEnv} {st : H.State} {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInvW f T structs env prev b) (hd : DefBlkW S f T env st prev)
    (he : H.enter structs env prev blk = some env₁) : DefPointW S f T b 0 env₁ st := by
  intro ba ka bk s hbl hs hsupp t ht hdom
  have hU := uniqueDefs_ofW hP
  have hSt : StmtAt f.skel ba ka t := stmtAt_of_hblock hbl hs ht
  rcases (domAt_stmt hU hSt).mp hdom with ⟨-, hk⟩ | ⟨hne, hanc⟩
  · exact absurd hk (Nat.not_lt_zero _)
  obtain ⟨e₀, hroot, hre⟩ := root_ancW hP hb hi.reach
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  obtain ⟨hopd, w, hw, hv⟩ : (∀ o ∈ s.inst.ops, ∀ x, o = .var x → DomAt f.skel T ba ka x) ∧
      ∃ w, env[t]? = some w ∧ S.val s env st = some w := by
    obtain ⟨-, -, hprev⟩ := hi
    cases prev with
    | none =>
      simp only at hprev
      rcases hanc.inv with h | ⟨i, hi', _⟩
      · exact absurd h hne
      · rw [hprev] at hi'; cases hi'
    | some p =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      rcases Steps.DomTree.anc_of_edge (hPreWith_valid hP) hpr hedge hanc with h | hanc'
      · exact absurd h hne
      · exact hd p rfl ba ka bk s hbl hs hsupp hanc' t ht
  have hnp : ∀ y ∈ s.dsts.map (·.1), y ∉ blk.phis.map (·.dst) := fun y hy hyp => by
    obtain ⟨φ, hφ, hφv⟩ := List.mem_map.mp hyp
    exact (stmtAt_of_hblock hbl hs hy).not_phi hU hmem (φ := φ) (by simpa [H.HBlock.skel] using hφ) hφv
  have hopsn : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, env₁[x]? = env[x]? := by
    intro o ho x hx
    refine enter_get he x fun hxp => ?_
    exact no_clobber_phi hU hroot hre hbs (by simpa [H.HBlock.skel] using hxp) hSt hdom
      (hopd o ho x (Operand.eq_var_of_mem_ids hx))
  exact ⟨hopd, w, by rw [enter_get he t (hnp t ht)]; exact hw, by rw [S.agree hsupp hopsn]; exact hv⟩

/-- Witness-parameterized `defPoint_succ`. -/
theorem defPointW_succ {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {structs : List (String × List Ty)}
    {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st : H.State} {vals : List H.Val} (hd : DefPointW S f T b k e st)
    (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hnew : S.supp s = true → ∃ w, S.val s e st = some w ∧ vals = [w]) : DefPointW S f T b (k + 1) e₁ st := by
  intro ba ka bk sa hbl hsa hsupp t ht hdom
  have hU := uniqueDefs_ofW hP
  obtain ⟨e₀, hroot, hre⟩ := root_ancW hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
  have hSt : StmtAt f.skel ba ka t := stmtAt_of_hblock hbl hsa ht
  by_cases htm : t ∈ s.dsts.map (·.1)
  · have hSs : StmtAt f.skel b k t := stmtAt_of_hblock hb hs htm
    obtain ⟨rfl, rfl⟩ := hSt.unique hU hSs
    have hbk : bk = blk := by rw [hb] at hbl; exact (Option.some.inj hbl).symm
    subst hbk
    have hsa' : sa = s := by rw [hs] at hsa; exact (Option.some.inj hsa).symm
    subst hsa'
    have hopd : ∀ o ∈ sa.inst.ops, ∀ x, o = .var x → DomAt f.skel T ba ka x := fun o ho x hox =>
      ops_domAtW hP hb hr hs o (by rw [← HInst.ops_eq_args]; exact ho) x hox
    refine ⟨hopd, ?_⟩
    obtain ⟨w, hw, rfl⟩ := hnew hsupp
    obtain ⟨t', ty, hty⟩ := S.single hsupp
    have ht' : t = t' := by simpa [hty] using htm
    subst ht'
    rw [hty] at hbv
    have he₁ := bindVals_single hbv
    have hopsn : ∀ o ∈ sa.inst.ops, ∀ x ∈ o.ids, e₁[x]? = e[x]? := fun o ho x hx => hframe x fun hxm =>
      Before.irrefl ((domAt_stmt hU (stmtAt_of_hblock hb hs hxm)).mp (hopd o ho x (Operand.eq_var_of_mem_ids hx)))
    exact ⟨w, by rw [he₁]; simp, by rw [S.agree hsupp hopsn]; exact hw⟩
  · have hd' : DomAt f.skel T b k t := (domAt_succ hbs hss hdom).resolve_right htm
    obtain ⟨hopd, w, hw, hv⟩ := hd ba ka bk sa hbl hsa hsupp t ht hd'
    refine ⟨hopd, w, by rw [hframe t htm]; exact hw, ?_⟩
    have hopsn : ∀ o ∈ sa.inst.ops, ∀ x ∈ o.ids, e₁[x]? = e[x]? := fun o ho x hx => hframe x fun hxm =>
      no_clobber_stmt hU hroot hre hSt (stmtAt_of_hblock hb hs hxm) hd' (hopd o ho x (Operand.eq_var_of_mem_ids hx))
    rw [S.agree hsupp hopsn]
    exact hv

/-- Witness-parameterized `defPoint_stab`. -/
theorem defPointW_stab {T : Steps.DomTree} {b k : Nat} {e : HEnv} {st st₁ : H.State} (hd : DefPointW S f T b k e st)
    (hV : EnvValid st.blocks.size e) (hext : st.Ext st₁) : DefPointW S f T b k e st₁ := by
  intro ba ka bk s hbl hs hsupp t ht hdom
  obtain ⟨hopd, w, hw, hv⟩ := hd ba ka bk s hbl hs hsupp t ht hdom
  exact ⟨hopd, w, hw, by rw [S.stab hsupp hV hext]; exact hv⟩

/-- Witness-parameterized `defPoint_edge`. -/
theorem defPointW_edge {T : Steps.DomTree} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) {e : HEnv} {st : H.State}
    (hd : DefPointW S f T b blk.body.length e st) : DefBlkW S f T e st (some b) := by
  intro p hp ba ka bk s hbl hs hsupp hanc t ht
  cases hp
  exact hd ba ka bk s hbl hs hsupp t ht (domAt_endW hb hanc (stmtAt_definedIn (stmtAt_of_hblock hbl hs ht)))

end Fe.Sonatina.Stage3.Place.DefFacts
