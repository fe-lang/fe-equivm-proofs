import Fe.Sonatina.Cfg.RangeGuard
import Fe.Sonatina.Stage3.Steps.CaeCheck
import Fe.Sonatina.Stage3.Steps.RangeRel

/-!
# The guard of a dominating block (`s4/passes`, T-CAE-3, class 7)

A decoder compares `gt a b` (or `lt`, `le`, `ge`), and on the edge where it is false computes `usubo b a` in a block the edge's
target dominates, not in the target itself.  `Cfg/RangeGuard.lean`'s `guardOf f RW u` is the relation `word y ≤ word x` on entering a
block `u` with one predecessor that branched on the comparison.  It holds wherever `u` dominates, as long as `x` and `y` keep their
values: in strict SSA they do when both are in scope at `u`'s entry (`scopedGuard`, checked by `Steps.useOk`), since no statement or phi
below `u` defines them (`not_def_below`, `not_phi_below`), and their words do not change as the state extends (`word_ext`).

`GuardPoint f RW b e st`: the relation of the scoped guard of each ancestor-or-self of `b` in the dominator tree holds at `e` and `st`.
It is kept through a statement or a call of `b` (`guardPoint_stmt`), through a block entry from the end of the predecessor, where it held
(`GuardBlk`), with the block's own guard (`guardPoint_zero`), and the entry block has no ancestor but itself, whose guard is none.
`guardDom f RW blk a b` finds a block on the dominator chain of `blk` (`domChain`) whose scoped guard is `(a, b)`.
-/

namespace Fe.Sonatina.Stage3.Place.Cae

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt DomTree UniqueDefs DefinedIn defList Def)
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of root_anc stmtAt_of_hblock enter_get)

theorem scopedGuard_spec {f : HFunc} (hP : hPre f = true) {RW : Hint} {u : HBlock} {x y : Nat}
    (h : scopedGuard f RW u = some (x, y)) :
    guardOf f RW u = some (x, y) ∧ DomAt f.skel f.dom u.id 0 x ∧ DomAt f.skel f.dom u.id 0 y := by
  unfold scopedGuard at h
  obtain ⟨⟨x', y'⟩, hg, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h
  · rename_i hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [Bool.and_eq_true] at hu
    exact ⟨hg, Steps.useOk_sound (hPre_ids hP) hu.1, Steps.useOk_sound (hPre_ids hP) hu.2⟩
  · cases h

/-- `word y ≤ word x` at `st`, of two scalars of 256 bits bound in `e`. -/
def GRel (e : HEnv) (st : H.State) (x y : Nat) : Prop :=
  ∃ X Y, e[x]? = some X ∧ e[y]? = some Y ∧ X.bits = 256 ∧ Y.bits = 256 ∧ st.word Y ≤ st.word X

/-- The relation of the scoped guard of each ancestor-or-self of `b` holds. -/
def GuardPoint (f : HFunc) (RW : Hint) (b : Nat) (e : HEnv) (st : H.State) : Prop :=
  ∀ u ublk x y, f.block? u = some ublk → scopedGuard f RW ublk = some (x, y) → f.dom.Anc u b → GRel e st x y

/-- On entering a block from `prev`: the relations held at the end of `prev`. -/
def GuardBlk (f : HFunc) (RW : Hint) (e : HEnv) (st : H.State) (prev : Option Nat) : Prop :=
  ∀ p, prev = some p → GuardPoint f RW p e st

/-! ## Nothing below `u` defines a value in scope at `u`'s entry -/

/-- A statement of a block `u` dominates does not define a value in scope at `u`'s entry. -/
theorem not_def_below {f : HFunc} (hP : hPre f = true) {u b k x : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hanc : f.dom.Anc u b) (hx : DomAt f.skel f.dom u 0 x) (hxs : x ∈ s.dsts.map (·.1)) : False := by
  have hU := uniqueDefs_of hP
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
  rcases (domAt_stmt hU (stmtAt_of_hblock hb hs hxs)).mp hx with ⟨-, hk⟩ | ⟨hne, hba⟩
  · exact Nat.not_lt_zero _ hk
  · exact hne (DomTree.anc_antisymm hroot hre hanc hba).symm

/-- A phi of a block `b` that a block `u ≠ b` dominates does not define a value in scope at `u`'s entry. -/
theorem not_phi_below {F : Fe.Sonatina.Func} (hU : UniqueDefs F) {T : DomTree} {e₀ u b x : Nat} {blk : Fe.Sonatina.Block}
    (hroot : T.idom.find? e₀ = none) (hre : T.Anc e₀ b) (hb : F.block? b = some blk) (hx : x ∈ blk.phis.map (·.dst))
    (hne : u ≠ b) (hanc : T.Anc u b) (hxu : DomAt F T u 0 x) : False := by
  have hbmem := List.mem_of_find?_eq_some hb
  have hid : blk.id = b := by simpa using List.find?_some hb
  obtain ⟨φ, hφ, hφx⟩ := List.mem_map.mp hx
  have hphi : (x, Def.phi b) ∈ defList F := by
    have := Steps.phi_def hbmem hφ
    rwa [hφx, hid] at this
  rcases hxu with hp | ⟨blk', hblk', hphi' | ⟨j, hj, s, hs, hv⟩⟩ | ⟨d, hne', hanc', blk', hblk', hdef⟩
  · obtain ⟨p, hp', hpv⟩ := List.mem_map.mp hp
    have h1 : (x, Def.param) ∈ defList F := by
      have := Steps.param_def hp'
      rwa [hpv] at this
    have := hU.fn h1 hphi
    cases this
  · obtain ⟨φ', hφ', hv'⟩ := List.mem_map.mp hphi'
    have hid' : blk'.id = u := by simpa using List.find?_some hblk'
    have h1 : (x, Def.phi u) ∈ defList F := by
      have := Steps.phi_def (List.mem_of_find?_eq_some hblk') hφ'
      rwa [hv', hid'] at this
    have := hU.fn h1 hphi
    injection this with h
    exact hne h
  · exact Nat.not_lt_zero _ hj
  · have hid' : blk'.id = d := by simpa using List.find?_some hblk'
    rcases hdef with hphi' | ⟨s, hs, hv⟩
    · obtain ⟨φ', hφ', hv'⟩ := List.mem_map.mp hphi'
      have h1 : (x, Def.phi d) ∈ defList F := by
        have := Steps.phi_def (List.mem_of_find?_eq_some hblk') hφ'
        rwa [hv', hid'] at this
      have := hU.fn h1 hphi
      injection this with h
      subst h
      exact hne (DomTree.anc_antisymm hroot hre hanc hanc')
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hs
      have hS : StmtAt F d j x := ⟨blk', s, hblk', hj, hv⟩
      have := hU.fn hS.def_mem hphi
      cases this

/-! ## The invariant along a run -/

/-- A statement or a call of `b`: the values in scope at the entry of an ancestor of `b` keep their values, and their words as the state
    extends. -/
theorem guardPoint_stmt {f : HFunc} (hP : hPre f = true) {RW : Hint} {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {structs : List (String × List Ty)} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val}
    (hG : GuardPoint f RW b e st) (hV : EnvValid st.blocks.size e) (hext : st.Ext st')
    (hbv : H.bindVals structs e s.dsts vals = some e₁) : GuardPoint f RW b e₁ st' := by
  intro u ublk x y hu hg hanc
  obtain ⟨X, Y, hX, hY, hXb, hYb, hle⟩ := hG u ublk x y hu hg hanc
  obtain ⟨-, hdx, hdy⟩ := scopedGuard_spec hP hg
  have huid : ublk.id = u := by simpa using List.find?_some hu
  rw [huid] at hdx hdy
  have hframe := (DefinedH.bindVals_get hbv).1
  refine ⟨X, Y, by rw [hframe x fun hm => not_def_below hP hb hr hs hanc hdx hm]; exact hX,
    by rw [hframe y fun hm => not_def_below hP hb hr hs hanc hdy hm]; exact hY, hXb, hYb, ?_⟩
  rw [word_ext hext (hV x X hX), word_ext hext (hV y Y hY)]
  exact hle

/-- Entering `b`: the relations of the strict ancestors held at the end of the predecessor, and the block's own guard on entering it. -/
theorem guardPoint_zero {f : HFunc} (hP : hPre f = true) {RW : Hint} {structs : List (String × List Ty)}
    {env env₁ : HEnv} {st : H.State} {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInv f structs env prev b) (hG : GuardBlk f RW env st prev)
    (hown : GFacts.Holds st env ⟨guardOf f RW blk, []⟩) (he : H.enter structs env prev blk = some env₁) :
    GuardPoint f RW b env₁ st := by
  intro u ublk x y hu hg hanc
  obtain ⟨hgo, hdx, hdy⟩ := scopedGuard_spec hP hg
  by_cases hub : u = b
  · subst hub
    obtain rfl : ublk = blk := Option.some.inj (hu.symm.trans hb)
    obtain ⟨X, Y, hX, hY, hXb, hYb, hle⟩ := (guard_enter hown he).1 x y hgo
    exact ⟨X, Y, hX, hY, hXb, hYb, hle⟩
  · have huid : ublk.id = u := by simpa using List.find?_some hu
    rw [huid] at hdx hdy
    obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hi.reach
    have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
    have hnp : ∀ z, DomAt f.skel f.dom u 0 z → z ∉ blk.phis.map (·.dst) := fun z hz hzp =>
      not_phi_below (uniqueDefs_of hP) hroot hre hbs (by simpa [H.HBlock.skel] using hzp) hub hanc hz
    obtain ⟨-, -, hprev⟩ := hi
    cases prev with
    | none =>
      simp only at hprev
      rcases hanc.inv with h | ⟨i, hi', -⟩
      · exact absurd h hub
      · rw [hprev] at hi'; cases hi'
    | some p =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      rcases Steps.DomTree.anc_of_edge (hPre_valid hP) hpr hedge hanc with h | hanc'
      · exact absurd h hub
      · obtain ⟨X, Y, hX, hY, hXb, hYb, hle⟩ := hG p rfl u ublk x y hu hg hanc'
        exact ⟨X, Y, by rw [enter_get he x (hnp x hdx)]; exact hX, by rw [enter_get he y (hnp y hdy)]; exact hY, hXb,
          hYb, hle⟩

/-! ## The check -/

theorem domChain_anc {T : DomTree} : ∀ {n b u : Nat}, u ∈ domChain T n b → T.Anc u b
  | 0, b, u, h => by
    simp only [domChain, List.mem_singleton] at h
    subst h
    exact .refl
  | n + 1, b, u, h => by
    simp only [domChain, List.mem_cons] at h
    rcases h with rfl | h
    · exact .refl
    · cases hp : T.idom.find? b with
      | none => rw [hp] at h; cases h
      | some p =>
        rw [hp] at h
        exact .step hp (domChain_anc h)

theorem guardDomM_eq (f : HFunc) (RW : Hint) (blk : HBlock) (a b : Nat) :
    guardDomM f f.blockMap (Steps.defsOf f.skel) f.dom RW blk a b = guardDom f RW blk a b := by
  simp only [guardDomM, guardDom, scopedGuardM, scopedGuard, HFunc.blockMap_find?]

/-- What `guardDom` says where `GuardPoint` holds: `word b ≤ word a`. -/
theorem guardDom_sound {f : HFunc} {RW : Hint} {b₀ : Nat} {blk : HBlock} (hb : f.block? b₀ = some blk) {e : HEnv}
    {st : H.State} (hG : GuardPoint f RW b₀ e st) {a b : Nat} (h : guardDom f RW blk a b = true) : GRel e st a b := by
  obtain ⟨u, hu, hg⟩ := List.any_eq_true.mp h
  have hid : blk.id = b₀ := by simpa using List.find?_some hb
  cases hub : f.block? u with
  | none => rw [hub] at hg; cases hg
  | some ublk =>
    rw [hub] at hg
    simp only [beq_iff_eq] at hg
    exact hG u ublk a b hub hg (hid ▸ domChain_anc hu)

/-- Witness-parameterized `scopedGuard_spec` using an explicit validated dominator tree `TD`. -/
theorem scopedGuardM_specW {f : HFunc} {TD : DomTree} (hP : hPreWith f.skel TD = true) {RW : Hint} {u : HBlock}
    {x y : Nat} (h : scopedGuardM f (Steps.defsOf f.skel) TD RW u = some (x, y)) :
    guardOf f RW u = some (x, y) ∧ DomAt f.skel TD u.id 0 x ∧ DomAt f.skel TD u.id 0 y := by
  unfold scopedGuardM at h
  obtain ⟨⟨x', y'⟩, hg, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h
  · rename_i hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [Bool.and_eq_true] at hu
    exact ⟨hg, Steps.useOk_sound (hPreWith_ids hP) hu.1, Steps.useOk_sound (hPreWith_ids hP) hu.2⟩
  · cases h

/-- Witness-parameterized `GuardPoint` using an explicit validated dominator tree `TD`. -/
def GuardPointW (f : HFunc) (TD : DomTree) (RW : Hint) (b : Nat) (e : HEnv) (st : H.State) : Prop :=
  ∀ u ublk x y, f.block? u = some ublk → scopedGuardM f (Steps.defsOf f.skel) TD RW ublk = some (x, y) →
    TD.Anc u b → GRel e st x y

/-- Witness-parameterized `GuardBlk` using an explicit validated dominator tree `TD`. -/
def GuardBlkW (f : HFunc) (TD : DomTree) (RW : Hint) (e : HEnv) (st : H.State) (prev : Option Nat) : Prop :=
  ∀ p, prev = some p → GuardPointW f TD RW p e st

/-- Witness-parameterized `not_def_below`. -/
theorem not_def_belowW {f : HFunc} {TD : DomTree} (hP : hPreWith f.skel TD = true) {u b k x : Nat}
    {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hanc : TD.Anc u b) (hx : DomAt f.skel TD u 0 x) (hxs : x ∈ s.dsts.map (·.1)) : False := by
  have hU := MemLeg.uniqueDefs_ofW hP
  obtain ⟨e₀, hroot, hre⟩ := MemLeg.root_ancW hP hb hr
  rcases (domAt_stmt hU (stmtAt_of_hblock hb hs hxs)).mp hx with ⟨-, hk⟩ | ⟨hne, hba⟩
  · exact Nat.not_lt_zero _ hk
  · exact hne (DomTree.anc_antisymm hroot hre hanc hba).symm

/-- Witness-parameterized `guardPoint_stmt`. -/
theorem guardPointW_stmt {f : HFunc} {TD : DomTree} (hP : hPreWith f.skel TD = true) {RW : Hint}
    {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {structs : List (String × List Ty)} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val}
    (hG : GuardPointW f TD RW b e st) (hV : EnvValid st.blocks.size e) (hext : st.Ext st')
    (hbv : H.bindVals structs e s.dsts vals = some e₁) : GuardPointW f TD RW b e₁ st' := by
  intro u ublk x y hu hg hanc
  obtain ⟨X, Y, hX, hY, hXb, hYb, hle⟩ := hG u ublk x y hu hg hanc
  obtain ⟨-, hdx, hdy⟩ := scopedGuardM_specW hP hg
  have huid : ublk.id = u := by simpa using List.find?_some hu
  rw [huid] at hdx hdy
  have hframe := (DefinedH.bindVals_get hbv).1
  refine ⟨X, Y, by rw [hframe x fun hm => not_def_belowW hP hb hr hs hanc hdx hm]; exact hX,
    by rw [hframe y fun hm => not_def_belowW hP hb hr hs hanc hdy hm]; exact hY, hXb, hYb, ?_⟩
  rw [word_ext hext (hV x X hX), word_ext hext (hV y Y hY)]
  exact hle

/-- Witness-parameterized `guardPoint_zero`. -/
theorem guardPointW_zero {f : HFunc} {TD : DomTree} (hP : hPreWith f.skel TD = true) {RW : Hint}
    {structs : List (String × List Ty)}
    {env env₁ : HEnv} {st : H.State} {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInvW f TD structs env prev b) (hG : GuardBlkW f TD RW env st prev)
    (hown : GFacts.Holds st env ⟨guardOf f RW blk, []⟩) (he : H.enter structs env prev blk = some env₁) :
    GuardPointW f TD RW b env₁ st := by
  intro u ublk x y hu hg hanc
  obtain ⟨hgo, hdx, hdy⟩ := scopedGuardM_specW hP hg
  by_cases hub : u = b
  · subst hub
    obtain rfl : ublk = blk := Option.some.inj (hu.symm.trans hb)
    obtain ⟨X, Y, hX, hY, hXb, hYb, hle⟩ := (guard_enter hown he).1 x y hgo
    exact ⟨X, Y, hX, hY, hXb, hYb, hle⟩
  · have huid : ublk.id = u := by simpa using List.find?_some hu
    rw [huid] at hdx hdy
    obtain ⟨e₀, hroot, hre⟩ := MemLeg.root_ancW hP hb hi.reach
    have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
    have hnp : ∀ z, DomAt f.skel TD u 0 z → z ∉ blk.phis.map (·.dst) := fun z hz hzp =>
      not_phi_below (MemLeg.uniqueDefs_ofW hP) hroot hre hbs (by simpa [H.HBlock.skel] using hzp) hub hanc hz
    obtain ⟨-, -, hprev⟩ := hi
    cases prev with
    | none =>
      simp only at hprev
      rcases hanc.inv with h | ⟨i, hi', -⟩
      · exact absurd h hub
      · rw [hprev] at hi'; cases hi'
    | some p =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      rcases Steps.DomTree.anc_of_edge (hPreWith_valid hP) hpr hedge hanc with h | hanc'
      · exact absurd h hub
      · obtain ⟨X, Y, hX, hY, hXb, hYb, hle⟩ := hG p rfl u ublk x y hu hg hanc'
        exact ⟨X, Y, by rw [enter_get he x (hnp x hdx)]; exact hX, by rw [enter_get he y (hnp y hdy)]; exact hY, hXb,
          hYb, hle⟩

/-- Witness-parameterized `guardDom_sound` for `guardDomM`. -/
theorem guardDomM_soundW {f : HFunc} {TD : DomTree} {RW : Hint} {b₀ : Nat} {blk : HBlock} (hb : f.block? b₀ = some blk)
    {e : HEnv} {st : H.State} (hG : GuardPointW f TD RW b₀ e st) {a b : Nat}
    (h : guardDomM f f.blockMap (Steps.defsOf f.skel) TD RW blk a b = true) : GRel e st a b := by
  obtain ⟨u, hu, hg⟩ := List.any_eq_true.mp h
  have hid : blk.id = b₀ := by simpa using List.find?_some hb
  rw [HFunc.blockMap_find?] at hg
  cases hub : f.block? u with
  | none => rw [hub] at hg; cases hg
  | some ublk =>
    rw [hub] at hg
    simp only [beq_iff_eq] at hg
    exact hG u ublk a b hub hg (hid ▸ domChain_anc hu)

end Fe.Sonatina.Stage3.Place.Cae
