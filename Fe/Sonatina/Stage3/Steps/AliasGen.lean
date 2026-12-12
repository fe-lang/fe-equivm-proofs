import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.DomPhi
import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.Stage3.Steps.AliasGenCheck
import Fe.Sonatina.Stage3.Steps.MemLegBlock
import Fe.Sonatina.Stage3.Steps.MemLegLoad
import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Stage3.Steps.ImmFold

/-!
# The aliases of a function: the invariant and the simulation (`s3/kb3`)

A checker whose pass replaces the uses of each value `v` of a list `L` by its alias `o` (an operand: a value or an immediate)
has the invariant `AliasPoint`: at a point where `v` and the value of `o` are in scope, `v` holds the value of `o`.  What it
needs of `L` is `Located`: each entry is located at a statement of `f` (a statement may have several results) after which `v`
and the value of `o` are in scope for the first time (`AtStmt`), usually the definition of `v` (`LocatedDef`), the alias's if
it is defined after `v`, or at the entry of a block one of whose phis is `v` (`AtEnter`): from each predecessor its operand is the
one the alias takes (the alias itself, or the alias's own operand when it is another phi of the block), or aliased to it there;
and `Covered`: the alias is in scope wherever `v` is read (`covered_of`, from `LocatedDef.target` and `covered_entry`).  The
rest is strict SSA: a value is not redefined while a value made from it is in scope (`DomFacts.no_clobber_*`).

Entries may justify each other around a loop (two phis of a header whose operands from the latch are aliased by entries that
read the phis): the simulation is an induction on the run (`execBlocks_mapV` over the blocks, `body_mapV` over the statements of
one), and each step uses only the invariant at an earlier point of the run (`alias_zero` the aliases at the end of the
predecessor, `alias_succ` those before the statement), so the justification is well founded on the run's length.

* **The invariant** (`AliasPoint`, `AliasBlk`): kept through a block entry (`alias_zero`), a statement that completes the
  entries it is the location of (`alias_succ`, `Completes`; `completes_of_idx` and `alias_succ_idx` for an obligation indexed
  by the results the statement produced, located at `v`'s definition; none for an entry located at a block entry,
  `entry_not_defined`) and a block end (`alias_edge`); under it an operand reads the same through the aliases
  (`aliasOp_agree`, `stmt_agree`, `term_agree`, `phi_agree`, `enter_map`).  A checker whose environments are related by its
  own relation uses only this half.
* **The simulation** (`aliasSim_genV`): `mapFunc L f` simulates `f` at the relation of a `SimInv` (its invariant `V` of the
  run's environments and states, kept by the run), given a `ClientV`: the checker's own fact at each point (`P`) and on
  entering each block (`Pb`), kept through the run, from which it shows that a statement completes its entries (`hidStep`,
  `hidCall`).  At `Rel.eqSub` (`SimInv.eqSub`) a state-free `Client` is one (`Client.toVAt`): `aliasSim_gen`.
-/

namespace Fe.Sonatina.Stage3.Place.AliasGen

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.ImmFold

/-! ## Statements -/

theorem stmtAt_definedIn {F : Func} {b k v : Nat} (h : StmtAt F b k v) : DefinedIn F b v := by
  obtain ⟨blk, s, hb, hs, hv⟩ := h
  exact ⟨blk, hb, Or.inr ⟨s, List.mem_of_getElem? hs, hv⟩⟩

theorem mem_of_idx {ds : List (Nat × Ty)} {j v : Nat} (h : (ds[j]?).map (·.1) = some v) : v ∈ ds.map (·.1) := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
  exact List.mem_map_of_mem (List.mem_of_getElem? hd)

theorem stmt_dsts_nodupW {f : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) {k : Nat} {s : HStmt} (hs : blk.body[k]? = some s) : (s.dsts.map (·.1)).Nodup :=
  (uniqueDefs_ofW hP).dsts (List.mem_map_of_mem (List.mem_of_find?_eq_some hb))
    (by simp [H.HBlock.skel, hs] : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩)

/-- The results of a statement of `f` are distinct. -/
theorem stmt_dsts_nodup {f : HFunc} (hP : hPre f = true) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    {k : Nat} {s : HStmt} (hs : blk.body[k]? = some s) : (s.dsts.map (·.1)).Nodup :=
  stmt_dsts_nodupW hP hb hs

/-- Witness-parameterized `same_stmt`: two statements of `f` that define `v` are one. -/
theorem same_stmtW {f : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true)
    {b k b' k' v : Nat} {blk blk' : HBlock} {s s' : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hv : v ∈ s.dsts.map (·.1))
    (hb' : f.block? b' = some blk') (hs' : blk'.body[k']? = some s') (hv' : v ∈ s'.dsts.map (·.1)) :
    b' = b ∧ k' = k ∧ blk' = blk ∧ s' = s := by
  obtain ⟨rfl, rfl⟩ := (stmtAt_of_hblock hb' hs' hv').unique (uniqueDefs_ofW hP) (stmtAt_of_hblock hb hs hv)
  obtain rfl : blk' = blk := Option.some.inj (hb'.symm.trans hb)
  obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Two statements of `f` that define `v` are one. -/
theorem same_stmt {f : HFunc} (hP : hPre f = true) {b k b' k' v : Nat} {blk blk' : HBlock} {s s' : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hv : v ∈ s.dsts.map (·.1))
    (hb' : f.block? b' = some blk') (hs' : blk'.body[k']? = some s') (hv' : v ∈ s'.dsts.map (·.1)) :
    b' = b ∧ k' = k ∧ blk' = blk ∧ s' = s :=
  same_stmtW hP hb hs hv hb' hs' hv'

theorem foldl_insert_other {k : Nat} :
    ∀ (zs : List ((Nat × Ty) × H.Val)) (e : HEnv), (∀ z ∈ zs, z.1.1 ≠ k) →
      (zs.foldl (fun env x => env.insert x.1.1 x.2) e)[k]? = e[k]?
  | [], _, _ => rfl
  | z :: zs, e, h => by
    rw [List.foldl_cons, foldl_insert_other zs _ (fun z' hz' => h z' (List.mem_cons_of_mem _ hz'))]
    simp [insert_get, h z (List.mem_cons_self ..)]

theorem foldl_insert_nth : ∀ (ds : List (Nat × Ty)) (vs : List H.Val) (e : HEnv) (j : Nat) (d : Nat × Ty) (v : H.Val),
    (ds.map (·.1)).Nodup → ds[j]? = some d → vs[j]? = some v →
      ((ds.zip vs).foldl (fun env x => env.insert x.1.1 x.2) e)[d.1]? = some v
  | [], _, _, j, _, _, _, h, _ => by simp at h
  | d₀ :: ds, [], _, j, _, _, _, _, h => by simp at h
  | d₀ :: ds, v₀ :: vs, e, 0, d, v, hnd, hd, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hd hv
    subst hd; subst hv
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [foldl_insert_other _ _ (fun z hz hzk => (List.nodup_cons.mp hnd).1
      (List.mem_map.mpr ⟨z.1, (List.of_mem_zip hz).1, hzk⟩))]
    simp [insert_get]
  | d₀ :: ds, v₀ :: vs, e, j + 1, d, v, hnd, hd, hv => by
    simp only [List.getElem?_cons_succ] at hd hv
    simp only [List.zip_cons_cons, List.foldl_cons]
    exact foldl_insert_nth ds vs _ j d v (List.nodup_cons.mp hnd).2 hd hv

/-- Binding distinct results: the result `j` is bound to the value `j`. -/
theorem bind_nth {structs : List (String × List Ty)} {e e₁ : HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs e ds vs = some e₁) (hnd : (ds.map (·.1)).Nodup) {j : Nat} {d : Nat × Ty} {v : H.Val}
    (hd : ds[j]? = some d) (hv : vs[j]? = some v) : e₁[d.1]? = some v := by
  obtain ⟨-, -, rfl⟩ := AdceH.bindVals_iff.mp h
  exact foldl_insert_nth ds vs e j d v hnd hd hv

/-- The value a phi takes on entry from `p` is the value of an operand it has for `p`. -/
theorem phiVal_some {env : HEnv} {p : Nat} {φ : Phi} {w : H.Val} (h : phiVal env (some p) φ = some w) :
    ∃ q ∈ φ.incoming, q.2 = p ∧ H.evalOp env q.1 = some w := by
  unfold phiVal at h
  rcases hf : φ.incoming.find? (·.2 == p) with _ | q
  · simp only [hf, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
  · simp only [hf, Option.bind_eq_bind, Option.bind_some] at h
    exact ⟨q, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, h⟩

/-! ## Scope -/

/-- What is in scope after a statement (a result of it, or in scope before it) is in scope wherever a result of the statement
    is (`b` below the root). -/
theorem domAt_after {F : Func} (hU : UniqueDefs F) {T : Steps.DomTree} {e b k ba ka a y : Nat}
    (hroot : T.idom.find? e = none) (hre : T.Anc e b) (hSa : StmtAt F ba ka a) (ha : DomAt F T b k a)
    (hy : StmtAt F ba ka y ∨ DomAt F T ba ka y) : DomAt F T b k y := by
  have hB := (domAt_stmt hU hSa).mp ha
  rcases hy with hSy | hy
  · exact (domAt_stmt hU hSy).mpr hB
  rcases hy with hp | ⟨blk, hblk, hphi | ⟨j, hj, s, hs, hv⟩⟩ | ⟨d, hne, hanc, hdef⟩
  · exact .inl hp
  · rcases hB with ⟨rfl, -⟩ | ⟨hne, hanc⟩
    · exact .inr (.inl ⟨blk, hblk, .inl hphi⟩)
    · exact .inr (.inr ⟨ba, hne, hanc, ⟨blk, hblk, .inl hphi⟩⟩)
  · rcases hB with ⟨rfl, hk⟩ | ⟨hne, hanc⟩
    · exact .inr (.inl ⟨blk, hblk, .inr ⟨j, Nat.lt_trans hj hk, s, hs, hv⟩⟩)
    · exact .inr (.inr ⟨ba, hne, hanc, ⟨blk, hblk, .inr ⟨s, List.mem_of_getElem? hs, hv⟩⟩⟩)
  · rcases hB with ⟨rfl, -⟩ | ⟨hne', hanc'⟩
    · exact .inr (.inr ⟨d, hne, hanc, hdef⟩)
    · refine .inr (.inr ⟨d, fun h => ?_, hanc.trans hanc', hdef⟩)
      subst h
      exact hne' (Steps.DomTree.anc_antisymm hroot hre hanc' hanc)

/-- What is in scope at the entry of `ba` is in scope wherever a phi of `ba` is (`b` below the root). -/
theorem domAt_after_entry {F : Func} (hU : UniqueDefs F) {T : Steps.DomTree} {e b k ba a y : Nat}
    (hroot : T.idom.find? e = none) (hre : T.Anc e b) (hPa : PhiAt F ba a) (ha : DomAt F T b k a)
    (hy : DomAt F T ba 0 y) : DomAt F T b k y := by
  have hB := (domAt_phi hU hPa).mp ha
  rcases hy with hp | ⟨blk, hblk, hphi | ⟨j, hj, -⟩⟩ | ⟨d, hne, hanc, hdef⟩
  · exact .inl hp
  · by_cases h : ba = b
    · subst h
      exact .inr (.inl ⟨blk, hblk, .inl hphi⟩)
    · exact .inr (.inr ⟨ba, h, hB, ⟨blk, hblk, .inl hphi⟩⟩)
  · exact absurd hj (Nat.not_lt_zero _)
  · refine .inr (.inr ⟨d, fun h => ?_, hanc.trans hB, hdef⟩)
    subst h
    exact hne (Steps.DomTree.anc_antisymm hroot hre hB hanc).symm

/-- A phi of a block of `f` is a phi of the block of `f.skel`. -/
theorem phiAt_of_hblock {f : HFunc} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) {φ : Phi}
    (hφ : φ ∈ blk.phis) : PhiAt f.skel b φ.dst :=
  ⟨blk.skel, by rw [skel_block?, hb]; rfl, List.mem_map_of_mem hφ⟩

/-! ## The invariant -/

section inv

variable {f : HFunc} {T : Steps.DomTree} {L : List (Nat × Operand)}

private theorem valid_idom_reach {F : Func} {T : Steps.DomTree} (hv : T.valid F = true)
    {b d : Nat} (hb : (F.block? b).isSome = true) (hr : (T.reach.find? b).isSome = true)
    (hi : T.idom.find? b = some d) : (T.reach.find? d).isSome = true ∧ (F.block? d).isSome = true := by
  unfold Steps.DomTree.valid at hv
  cases he : F.blocks.head? with
  | none => rw [he] at hv; cases hv
  | some e =>
    rw [he] at hv
    dsimp only at hv
    simp only [Bool.and_eq_true] at hv
    have hroot : T.idom.find? e.id = none := Option.isNone_iff_eq_none.mp hv.1.1.1.2
    have hblocks := hv.2
    cases hpe : T.post.find? e.id with
    | none => rw [hpe] at hblocks; cases hblocks
    | some pe =>
      rw [hpe] at hblocks
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hblocks
      obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hb
      have hmem := List.mem_of_find?_eq_some hblk
      have hid : blk.id = b := by simpa using List.find?_some hblk
      rcases hblocks blk hmem with h | ⟨h1, _⟩
      · rw [hid, hr] at h; cases h
      rcases h1 with hbe | h1
      · rw [hid] at hbe; subst hbe; rw [hroot] at hi; cases hi
      rw [hid, hi] at h1
      cases hpb : T.post.find? b with
      | none => rw [hpb] at h1; cases h1
      | some kb =>
        rw [hpb] at h1
        simp only [Bool.and_eq_true] at h1
        refine ⟨h1.1.1, ?_⟩
        have hsd := h1.1.2
        unfold Steps.succMap at hsd
        rw [Steps.NatMap.find?_ofList] at hsd
        obtain ⟨ss, hss⟩ := Option.isSome_iff_exists.mp hsd
        have hm := List.mem_map.mp (Steps.mem_of_lookup hss)
        obtain ⟨blk', hblk', hpair⟩ := hm
        have hbid : blk'.id = d := (Prod.mk.inj hpair).1
        exact List.find?_isSome.mpr ⟨blk', hblk', by simp [hbid]⟩

theorem valid_anc_reach {F : Func} {T : Steps.DomTree} (hv : T.valid F = true)
    {a b : Nat} (hanc : T.Anc a b) (hb : (F.block? b).isSome = true)
    (hr : (T.reach.find? b).isSome = true) : (T.reach.find? a).isSome = true := by
  induction hanc with
  | refl => exact hr
  | @step x p hxp _ ih =>
    obtain ⟨hrp, hbp⟩ := valid_idom_reach hv hb hr hxp
    exact ih hbp hrp

def AtStmtW (f : HFunc) (T : Steps.DomTree) (ba ka v : Nat) (o : Operand) : Prop :=
  ∃ blk s, f.block? ba = some blk ∧ blk.body[ka]? = some s ∧
    (v ∈ s.dsts.map (·.1) ∨ ∃ x, o = .var x ∧ x ∈ s.dsts.map (·.1)) ∧
    ((T.reach.find? ba).isSome = true → v ∈ s.dsts.map (·.1) ∨ DomAt f.skel T ba ka v) ∧
    ((T.reach.find? ba).isSome = true → ∀ x, o = .var x → x ∈ s.dsts.map (·.1) ∨ DomAt f.skel T ba ka x)

/-- `v ↦ o` is located at statement `ka` of block `ba`: after it `v` and the value of `o` (if it is one) are in scope for the
    first time, the statement defines one of them, and each is defined by it or in scope before it.  Usually it is the
    definition of `v` (`LocatedDef`); it is the alias's when the alias is defined after `v`.  The statement completes the
    entry (`Completes`). -/
def AtStmt (f : HFunc) (ba ka v : Nat) (o : Operand) : Prop :=
  ∃ blk s, f.block? ba = some blk ∧ blk.body[ka]? = some s ∧
    (v ∈ s.dsts.map (·.1) ∨ ∃ x, o = .var x ∧ x ∈ s.dsts.map (·.1)) ∧
    (v ∈ s.dsts.map (·.1) ∨ DomAt f.skel f.dom ba ka v) ∧
    ∀ x, o = .var x → x ∈ s.dsts.map (·.1) ∨ DomAt f.skel f.dom ba ka x

theorem AtStmt.toW {ba ka v : Nat} {o : Operand} (h : AtStmt f ba ka v o) : AtStmtW f f.dom ba ka v o :=
  let ⟨blk, s, hb, hs, h1, h2, h3⟩ := h
  ⟨blk, s, hb, hs, h1, fun _ => h2, fun _ => h3⟩

/-- The operand `t` the alias `o` takes on entering `blk` from `p`: when `o` is a phi `ψ` of the block, an operand of `ψ` from `p`
    (`enter` binds the phis at once, each to its operand's value before the entry); otherwise `o` itself, whose value entering
    keeps. -/
def EnterOp (blk : HBlock) (p : Nat) (o t : Operand) : Prop :=
  (∃ ψ ∈ blk.phis, o = .var ψ.dst ∧ ∃ q ∈ ψ.incoming, q.2 = p ∧ q.1 = t) ∨
    (∀ x, o = .var x → x ∉ blk.phis.map (·.dst)) ∧ t = o

def AtEnterW (f : HFunc) (T : Steps.DomTree) (L : List (Nat × Operand)) (ba v : Nat) (o : Operand) : Prop :=
  ∃ blk φ, f.block? ba = some blk ∧ φ ∈ blk.phis ∧ φ.dst = v ∧
    (∀ x, o = .var x → DomAt f.skel T ba 0 x) ∧
    ∀ q ∈ φ.incoming, (∃ pblk, f.block? q.2 = some pblk ∧ ba ∈ pblk.term.succs) →
      ∀ t, EnterOp blk q.2 o t → q.1 = t ∨ ∃ y, q.1 = .var y ∧ L.lookup y = some t

/-- `v ↦ o` is located at the entry of block `ba`, where `enter` binds `v` (and the alias, when it is a phi of `ba`).  It requires:
    * `v` is the result of a phi `φ` of `ba`;
    * the value of `o`, if it is one, is in scope at the entry of `ba` (a phi of `ba`, a parameter, or defined strictly above);
    * for each real predecessor `p` of `ba` (a block of `f` whose terminator lists `ba`), each operand `a` of `φ` from `p` and each
      operand `t` the alias takes on entering from `p` (`EnterOp`): `a` is `t`, or a value that `L` aliases to `t`.

    Entering `ba` from `p` binds `v` to the value of `a` and the alias to the value of `t`, both read at the end of `p`, where the
    aliases hold (`AliasBlk`): so the two are one (`alias_zero`).  No statement defines `v` or the alias where `v` is in scope
    (`entry_not_defined`), so a client owes nothing for the entry.  Two phis of a loop header whose operands from the latch are
    aliased are such an entry: each is justified at the latch's end by entries that were themselves justified earlier in the
    same run, and the simulation's induction on the run (`execBlocks_mapV`, then `body_mapV`) reads at each point only what held
    at an earlier one, so the justification may go around the loop. -/
abbrev AtEnter (f : HFunc) (L : List (Nat × Operand)) (ba v : Nat) (o : Operand) : Prop :=
  AtEnterW f f.dom L ba v o

/-- `v ↦ o` is located at the entry of block `ba` with every operand of `v`'s phi from a real predecessor `o` itself, which is no
    phi of `ba` and in scope at its entry: the case of `AtEnter` that `BranchPrune`'s folded phis are (`AtEntry.enter`). -/
def AtEntry (f : HFunc) (ba v : Nat) (o : Operand) : Prop :=
  ∃ blk φ, f.block? ba = some blk ∧ φ ∈ blk.phis ∧ φ.dst = v ∧
    (∀ q ∈ φ.incoming, (∃ pblk, f.block? q.2 = some pblk ∧ ba ∈ pblk.term.succs) → q.1 = o) ∧
    ∀ x, o = .var x → x ∉ blk.phis.map (·.dst) ∧ DomAt f.skel f.dom ba 0 x

theorem AtEntry.enter {ba v : Nat} {o : Operand} (h : AtEntry f ba v o) : AtEnter f L ba v o := by
  obtain ⟨blk, φ, hb, hφ, hv, hinc, hsx⟩ := h
  refine ⟨blk, φ, hb, hφ, hv, fun x hx => (hsx x hx).2, fun q hq hp t ht => .inl ?_⟩
  rcases ht with ⟨ψ, hψ, rfl, -⟩ | ⟨-, rfl⟩
  · exact absurd (List.mem_map_of_mem hψ) (hsx _ rfl).1
  · exact hinc q hq hp

def LocatedW (f : HFunc) (T : Steps.DomTree) (L : List (Nat × Operand)) : Prop :=
  ∀ v o, L.lookup v = some o → (∃ ba ka, AtStmtW f T ba ka v o) ∨ ∃ ba, AtEnterW f T L ba v o

/-- Each entry of `L` is located at a statement (`AtStmt`) or at a block entry (`AtEnter`). -/
def Located (f : HFunc) (L : List (Nat × Operand)) : Prop :=
  ∀ v o, L.lookup v = some o → (∃ ba ka, AtStmt f ba ka v o) ∨ ∃ ba, AtEnter f L ba v o

theorem Located.toW (h : Located f L) : LocatedW f f.dom L := fun v o hl =>
  (h v o hl).imp_left fun ⟨ba, ka, ha⟩ => ⟨ba, ka, ha.toW⟩

def CoveredW (f : HFunc) (T : Steps.DomTree) (L : List (Nat × Operand)) : Prop :=
  ∀ v x, L.lookup v = some (.var x) → ∀ b blk, f.block? b = some blk → (T.reach.find? b).isSome = true →
    (∀ k s, blk.body[k]? = some s → Operand.var v ∈ s.inst.ops → DomAt f.skel T b k x) ∧
    (Operand.var v ∈ blk.term.ops → DomAt f.skel T b blk.body.length x) ∧
    ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, q.1 = .var v → ∀ pblk, f.block? q.2 = some pblk →
      (T.reach.find? q.2).isSome = true → DomAt f.skel T q.2 pblk.body.length x

/-- The alias of an aliased value is in scope wherever a reachable block reads the value: a statement, the terminator, or a phi
    from a reachable predecessor (at its end). -/
abbrev Covered (f : HFunc) (L : List (Nat × Operand)) : Prop :=
  CoveredW f f.dom L

def DefLocatedW (f : HFunc) (T : Steps.DomTree) (v : Nat) (o : Operand) : Prop :=
  ∃ ba ka blk s, f.block? ba = some blk ∧ blk.body[ka]? = some s ∧
    v ∈ s.dsts.map (·.1) ∧ ((T.reach.find? ba).isSome = true → ∀ x, o = .var x → DomAt f.skel T ba ka x)

/-- The usual location of the entry `v ↦ o`: `v` is a result of a statement of `f`, and the value of `o`, if it is one, is in scope
    at that statement. -/
def DefLocated (f : HFunc) (v : Nat) (o : Operand) : Prop :=
  ∃ ba ka blk s, f.block? ba = some blk ∧ blk.body[ka]? = some s ∧
    v ∈ s.dsts.map (·.1) ∧ ∀ x, o = .var x → DomAt f.skel f.dom ba ka x

theorem DefLocated.toW {v : Nat} {o : Operand} (h : DefLocated f v o) : DefLocatedW f f.dom v o :=
  let ⟨ba, ka, blk, s, hb, hs, hv, hx⟩ := h
  ⟨ba, ka, blk, s, hb, hs, hv, fun _ => hx⟩

def LocatedDefW (f : HFunc) (T : Steps.DomTree) (L : List (Nat × Operand)) : Prop :=
  ∀ v o, L.lookup v = some o → DefLocatedW f T v o

/-- Each entry of `L` has the usual location. -/
def LocatedDef (f : HFunc) (L : List (Nat × Operand)) : Prop :=
  ∀ v o, L.lookup v = some o → DefLocated f v o

theorem LocatedDef.toW (h : LocatedDef f L) : LocatedDefW f f.dom L := fun v o hl => (h v o hl).toW

def LocatedMixW (f : HFunc) (T : Steps.DomTree) (L : List (Nat × Operand)) : Prop :=
  ∀ v o, L.lookup v = some o → DefLocatedW f T v o ∨ ∃ ba, AtEnterW f T L ba v o

/-- Each entry of `L` is located at `v`'s definition (`DefLocated`) or at a block entry (`AtEnter`). -/
def LocatedMix (f : HFunc) (L : List (Nat × Operand)) : Prop :=
  ∀ v o, L.lookup v = some o → DefLocated f v o ∨ ∃ ba, AtEnter f L ba v o

theorem LocatedMix.toW (h : LocatedMix f L) : LocatedMixW f f.dom L :=
  fun v o hl => (h v o hl).imp_left DefLocated.toW

theorem LocatedDefW.mix (hN : LocatedDefW f T L) : LocatedMixW f T L := fun v o hl => .inl (hN v o hl)

theorem LocatedDef.mix (hN : LocatedDef f L) : LocatedMix f L := fun v o hl => .inl (hN v o hl)

theorem LocatedDefW.located (hN : LocatedDefW f T L) : LocatedW f T L := fun v o hl => by
  obtain ⟨ba, ka, blk, s, hb, hs, hv, hdx⟩ := hN v o hl
  exact .inl ⟨ba, ka, blk, s, hb, hs, .inl hv, fun _ => .inl hv, fun hrb x hx => .inr (hdx hrb x hx)⟩

theorem LocatedDef.located (hN : LocatedDef f L) : Located f L := fun v o hl => by
  obtain ⟨ba, ka, blk, s, hb, hs, hv, hdx⟩ := hN v o hl
  exact .inl ⟨ba, ka, blk, s, hb, hs, .inl hv, .inl hv, fun x hx => .inr (hdx x hx)⟩

theorem LocatedDefW.target (hP : hPreWith f.skel T = true) (hN : LocatedDefW f T L) {v : Nat} {o : Operand}
    (hl : L.lookup v = some o) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (T.reach.find? b).isSome = true) (hv : DomAt f.skel T b k v) :
    ∀ x, o = .var x → DomAt f.skel T b k x := fun x hx => by
  obtain ⟨ba, ka, bl, s, hbl, hsl, hvm, hdx⟩ := hN v o hl
  obtain ⟨e₀, hroot, hre⟩ := root_ancW hP hb hr
  have hS := stmtAt_of_hblock hbl hsl hvm
  have hrba : (T.reach.find? ba).isSome = true := by
    rcases (domAt_stmt (uniqueDefs_ofW hP) hS).mp hv with ⟨rfl, -⟩ | ⟨-, hanc⟩
    · exact hr
    · exact valid_anc_reach (hPreWith_valid hP) hanc (by rw [skel_block?, hb]; rfl) hr
  exact domAt_after (uniqueDefs_ofW hP) hroot hre hS hv (.inr (hdx hrba x hx))

/-- Located at `v`'s definition, the alias is in scope wherever `v` is. -/
theorem LocatedDef.target (hP : hPre f = true) (hN : LocatedDef f L) {v : Nat} {o : Operand} (hl : L.lookup v = some o)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hv : DomAt f.skel f.dom b k v) : ∀ x, o = .var x → DomAt f.skel f.dom b k x :=
  hN.toW.target hP hl hb hr hv

theorem covered_entryW (hP : hPreWith f.skel T = true) {ba v : Nat} {o : Operand} (hE : AtEnterW f T L ba v o)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true)
    (hv : DomAt f.skel T b k v) : ∀ x, o = .var x → DomAt f.skel T b k x := fun x hx => by
  obtain ⟨bl, φ, hbl, hφ, rfl, hsx, -⟩ := hE
  obtain ⟨e₀, hroot, hre⟩ := root_ancW hP hb hr
  exact domAt_after_entry (uniqueDefs_ofW hP) hroot hre (phiAt_of_hblock hbl hφ) hv (hsx x hx)

/-- Located at a block entry, the alias is in scope wherever `v` is. -/
theorem covered_entry (hP : hPre f = true) {ba v : Nat} {o : Operand} (hE : AtEnter f L ba v o) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hv : DomAt f.skel f.dom b k v) :
    ∀ x, o = .var x → DomAt f.skel f.dom b k x :=
  covered_entryW hP hE hb hr hv

theorem LocatedMixW.located (hN : LocatedMixW f T L) : LocatedW f T L := fun v o hl => by
  rcases hN v o hl with ⟨ba, ka, blk, s, hb, hs, hv, hdx⟩ | hE
  · exact .inl ⟨ba, ka, blk, s, hb, hs, .inl hv, fun _ => .inl hv, fun hrb x hx => .inr (hdx hrb x hx)⟩
  · exact .inr hE

theorem LocatedMix.located (hN : LocatedMix f L) : Located f L := fun v o hl => by
  rcases hN v o hl with ⟨ba, ka, blk, s, hb, hs, hv, hdx⟩ | hE
  · exact .inl ⟨ba, ka, blk, s, hb, hs, .inl hv, .inl hv, fun x hx => .inr (hdx x hx)⟩
  · exact .inr hE

theorem LocatedMixW.target (hP : hPreWith f.skel T = true) (hN : LocatedMixW f T L) {v x : Nat}
    (hl : L.lookup v = some (.var x)) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (T.reach.find? b).isSome = true) (hv : DomAt f.skel T b k v) :
    DomAt f.skel T b k x := by
  rcases hN v _ hl with ⟨ba, ka, bl, s, hbl, hsl, hvm, hdx⟩ | ⟨ba, hE⟩
  · obtain ⟨e₀, hroot, hre⟩ := root_ancW hP hb hr
    have hS := stmtAt_of_hblock hbl hsl hvm
    have hrba : (T.reach.find? ba).isSome = true := by
      rcases (domAt_stmt (uniqueDefs_ofW hP) hS).mp hv with ⟨rfl, -⟩ | ⟨-, hanc⟩
      · exact hr
      · exact valid_anc_reach (hPreWith_valid hP) hanc (by rw [skel_block?, hb]; rfl) hr
    exact domAt_after (uniqueDefs_ofW hP) hroot hre hS hv (.inr (hdx hrba x rfl))
  · exact covered_entryW hP hE hb hr hv x rfl

/-- Located at `v`'s definition or at a block entry, the alias is in scope wherever `v` is. -/
theorem LocatedMix.target (hP : hPre f = true) (hN : LocatedMix f L) {v x : Nat} (hl : L.lookup v = some (.var x)) {b k : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hv : DomAt f.skel f.dom b k v) :
    DomAt f.skel f.dom b k x :=
  hN.toW.target hP hl hb hr hv

theorem phi_op_domAtW (hP : hPreWith f.skel T = true) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (T.reach.find? b).isSome = true) {φ : Phi} (hφ : φ ∈ blk.phis) {q : Operand × Nat} (hq : q ∈ φ.incoming)
    {pblk : HBlock} (hpb : f.block? q.2 = some pblk) (hpr : (T.reach.find? q.2).isSome = true) {u : Nat}
    (hu : q.1 = .var u) : DomAt f.skel T q.2 pblk.body.length u := by
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  have hr' : (T.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  obtain ⟨hphis, -, -⟩ := Steps.ssa_block (hPreWith_ssa hP) hmem hr'
  have hok := hphis φ (by simpa [H.HBlock.skel] using hφ) q (by simpa [H.HBlock.skel] using hq) hpr
  rw [hu] at hok
  rcases Steps.phiUseOkE_sound_of_check (hPreWith_ids hP) (Steps.ssa_euler (hPreWith_ssa hP)) hok with hpar | ⟨d, hanc, hdef⟩
  · exact .inl hpar
  · exact domAt_endW hpb hanc hdef

/-- An operand that a phi of a reachable block takes from a reachable predecessor is in scope at the predecessor's end. -/
theorem phi_op_domAt (hP : hPre f = true) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {φ : Phi} (hφ : φ ∈ blk.phis) {q : Operand × Nat} (hq : q ∈ φ.incoming)
    {pblk : HBlock} (hpb : f.block? q.2 = some pblk) (hpr : (f.dom.reach.find? q.2).isSome = true) {u : Nat}
    (hu : q.1 = .var u) : DomAt f.skel f.dom q.2 pblk.body.length u :=
  phi_op_domAtW hP hb hr hφ hq hpb hpr hu

theorem covered_ofW (hP : hPreWith f.skel T = true)
    (hT : ∀ v x, L.lookup v = some (.var x) → ∀ b k blk, f.block? b = some blk → (T.reach.find? b).isSome = true →
      DomAt f.skel T b k v → DomAt f.skel T b k x) : CoveredW f T L := by
  intro v x hl b blk hb hr
  exact ⟨fun k s hs ho => hT v x hl b k blk hb hr
      (ops_domAtW hP hb hr hs _ (by rw [← HInst.ops_eq_args]; exact ho) v rfl),
    fun ho => hT v x hl b _ blk hb hr (term_ops_domAtW hP hb hr _ ho v rfl),
    fun φ hφ q hq hqv pblk hpb hpr => hT v x hl _ _ pblk hpb hpr (phi_op_domAtW hP hb hr hφ hq hpb hpr hqv)⟩

/-- `Covered` from each entry's alias being in scope wherever the value is, in a reachable block (`LocatedDef.target`,
    `covered_entry`). -/
theorem covered_of (hP : hPre f = true)
    (hT : ∀ v x, L.lookup v = some (.var x) → ∀ b k blk, f.block? b = some blk → (f.dom.reach.find? b).isSome = true →
      DomAt f.skel f.dom b k v → DomAt f.skel f.dom b k x) : Covered f L :=
  covered_ofW hP hT

theorem LocatedMixW.covered (hP : hPreWith f.skel T = true) (hN : LocatedMixW f T L) : CoveredW f T L :=
  covered_ofW hP fun _ _ hl _ _ _ hb hr hv => hN.target hP hl hb hr hv

theorem LocatedMix.covered (hP : hPre f = true) (hN : LocatedMix f L) : Covered f L :=
  hN.toW.covered hP

theorem LocatedDefW.covered (hP : hPreWith f.skel T = true) (hN : LocatedDefW f T L) : CoveredW f T L :=
  covered_ofW hP fun _ x hl _ _ _ hb hr hv => hN.target hP hl hb hr hv x rfl

theorem LocatedDef.covered (hP : hPre f = true) (hN : LocatedDef f L) : Covered f L :=
  hN.toW.covered hP

def AliasPointW (f : HFunc) (T : Steps.DomTree) (L : List (Nat × Operand)) (b k : Nat) (e : HEnv) : Prop :=
  ∀ v o, L.lookup v = some o → DomAt f.skel T b k v → (∀ x, o = .var x → DomAt f.skel T b k x) →
    ∃ val, e[v]? = some val ∧ H.evalOp e o = some val

/-- At the point before statement `k` of block `b` (before the terminator for `k` the statement count): each value in
    scope that has an alias in scope holds the value of its alias. -/
abbrev AliasPoint (f : HFunc) (L : List (Nat × Operand)) (b k : Nat) (e : HEnv) : Prop :=
  AliasPointW f f.dom L b k e

def AliasBlkW (f : HFunc) (T : Steps.DomTree) (L : List (Nat × Operand)) (e : HEnv) (prev : Option Nat) : Prop :=
  ∀ p, prev = some p → ∀ pblk, f.block? p = some pblk → AliasPointW f T L p pblk.body.length e

/-- On entering a block from `prev` (before its phis): the same at the end of `prev`. -/
abbrev AliasBlk (f : HFunc) (L : List (Nat × Operand)) (e : HEnv) (prev : Option Nat) : Prop :=
  AliasBlkW f f.dom L e prev

def CompletesW (f : HFunc) (T : Steps.DomTree) (L : List (Nat × Operand)) (b k : Nat) (s : HStmt) (e₁ : HEnv) : Prop :=
  ∀ v o, L.lookup v = some o → (v ∈ s.dsts.map (·.1) ∨ ∃ x, o = .var x ∧ x ∈ s.dsts.map (·.1)) →
    DomAt f.skel T b (k + 1) v → (∀ x, o = .var x → DomAt f.skel T b (k + 1) x) →
    ∃ val, e₁[v]? = some val ∧ H.evalOp e₁ o = some val

/-- What the statement `s` at `(b, k)` gives, binding `e₁`: each entry it completes (it defines the value or its alias, and both
    are in scope after it) holds after it. -/
abbrev Completes (f : HFunc) (L : List (Nat × Operand)) (b k : Nat) (s : HStmt) (e₁ : HEnv) : Prop :=
  CompletesW f f.dom L b k s e₁

theorem alias_zeroW (hP : hPreWith f.skel T = true) (hW : LocatedW f T L) {structs : List (String × List Ty)}
    {env env₁ : HEnv} {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInvW f T structs env prev b) (ha : AliasBlkW f T L env prev)
    (he : H.enter structs env prev blk = some env₁) : AliasPointW f T L b 0 env₁ := by
  intro v o hl hv hx
  have hU := uniqueDefs_ofW hP
  obtain ⟨e₀, hroot, hre⟩ := root_ancW hP hb hi.reach
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hpred : ∀ d, d ≠ b → T.Anc d b → v ∉ blk.phis.map (·.dst) → (∀ x, o = .var x → x ∉ blk.phis.map (·.dst)) →
      (∀ p pb, f.block? p = some pb → (T.reach.find? p).isSome = true → T.Anc d p →
        DomAt f.skel T p pb.body.length v ∧ ∀ x, o = .var x → DomAt f.skel T p pb.body.length x) →
      ∃ val, env₁[v]? = some val ∧ H.evalOp env₁ o = some val := by
    intro d hne hanc hvn hxn hend
    obtain ⟨-, -, hprev⟩ := hi
    cases prev with
    | none =>
      simp only at hprev
      rcases hanc.inv with h | ⟨i, hi', _⟩
      · exact absurd h hne
      · rw [hprev] at hi'; cases hi'
    | some p =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      have hanc' := (Steps.DomTree.anc_of_edge (hPreWith_valid hP) hpr hedge hanc).resolve_left hne
      obtain ⟨pb, hpb, -⟩ := edge_skel.mp hedge
      obtain ⟨hvp, hxp⟩ := hend p pb hpb hpr hanc'
      obtain ⟨val, h1, h2⟩ := ha p rfl pb hpb v o hl hvp hxp
      have hon : H.evalOp env₁ o = H.evalOp env o := by
        cases o with
        | imm _ _ => rfl
        | var x => exact enter_get he x (hxn x rfl)
      exact ⟨val, by rw [enter_get he v hvn]; exact h1, by rw [hon]; exact h2⟩
  rcases hW v o hl with ⟨ba, ka, bl, s, hbl, hsl, hdef, hscv, hscx⟩ | ⟨ba, bl, φ, hbl, hφ, rfl, hsx, hinc⟩
  · obtain ⟨w, hSw, hw⟩ : ∃ w, StmtAt f.skel ba ka w ∧ DomAt f.skel T b 0 w := by
      rcases hdef with hvd | ⟨x, rfl, hxd⟩
      · exact ⟨v, stmtAt_of_hblock hbl hsl hvd, hv⟩
      · exact ⟨x, stmtAt_of_hblock hbl hsl hxd, hx x rfl⟩
    rcases (domAt_stmt hU hSw).mp hw with ⟨-, hk⟩ | ⟨hne, hanc⟩
    · exact absurd hk (Nat.not_lt_zero _)
    have hrba : (T.reach.find? ba).isSome = true :=
      valid_anc_reach (hPreWith_valid hP) hanc (by rw [skel_block?, hb]; rfl) hi.reach
    have hloc : ∀ u, u ∈ s.dsts.map (·.1) ∨ DomAt f.skel T ba ka u →
        StmtAt f.skel ba ka u ∨ DomAt f.skel T ba ka u := fun u hu => hu.imp_left (stmtAt_of_hblock hbl hsl)
    have hnp : ∀ u, u ∈ s.dsts.map (·.1) ∨ DomAt f.skel T ba ka u → u ∉ blk.phis.map (·.dst) := fun u hu hup => by
      rcases hloc u hu with hSu | hdu
      · obtain ⟨φ, hφ, hφu⟩ := List.mem_map.mp hup
        exact hSu.not_phi hU hmem (φ := φ) (by simpa [H.HBlock.skel] using hφ) hφu
      · exact no_clobber_phi hU hroot hre hbs (by simpa [H.HBlock.skel] using hup) hSw hw hdu
    refine hpred ba hne hanc (hnp v (hscv hrba)) (fun x hxo => hnp x (hscx hrba x hxo)) fun p pb hpb hpr hanc' => ?_
    obtain ⟨e₁, hroot', hre'⟩ := root_ancW hP hpb hpr
    have hwp : DomAt f.skel T p pb.body.length w := domAt_endW hpb hanc' (stmtAt_definedIn hSw)
    exact ⟨domAt_after hU hroot' hre' hSw hwp (hloc v (hscv hrba)),
      fun x hxo => domAt_after hU hroot' hre' hSw hwp (hloc x (hscx hrba x hxo))⟩
  have hPv := phiAt_of_hblock hbl hφ
  by_cases hba : ba = b
  · subst hba
    obtain rfl : blk = bl := Option.some.inj (hb.symm.trans hbl)
    obtain ⟨vals, hpv, hbv⟩ : ∃ vals, phiVals env prev blk.phis = some vals ∧
        H.bindVals structs env (blk.phis.map fun φ => (φ.dst, φ.ty)) vals = some env₁ := by
      rw [enter_phiVals] at he
      rcases hvs : phiVals env prev blk.phis with _ | vals
      · rw [hvs] at he; cases he
      · rw [hvs] at he; exact ⟨vals, rfl, he⟩
    have hnd : (blk.phis.map (·.dst)).Nodup := by simpa [H.HBlock.skel] using hU.phis hmem
    obtain ⟨w, hw, -, hget⟩ := enter_phis_get blk.phis vals env env₁ hpv hbv hnd φ hφ
    have hr := hi.reach
    obtain ⟨-, -, hprev⟩ := hi
    cases prev with
    | none => cases hw
    | some p =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      obtain ⟨pb, hpb, hsucc⟩ := edge_skel.mp hedge
      obtain ⟨q, hq, rfl, hqw⟩ := phiVal_some hw
      obtain ⟨t, ht, hot, hts⟩ : ∃ t, EnterOp blk q.2 o t ∧ H.evalOp env₁ o = H.evalOp env t ∧
          ∀ u, t = .var u → DomAt f.skel T q.2 pb.body.length u := by
        by_cases hop : ∃ ψ ∈ blk.phis, o = .var ψ.dst
        · obtain ⟨ψ, hψ, rfl⟩ := hop
          obtain ⟨w', hw', -, hget'⟩ := enter_phis_get blk.phis vals env env₁ hpv hbv hnd ψ hψ
          obtain ⟨q', hq', hq'2, hq'w⟩ := phiVal_some hw'
          refine ⟨q'.1, .inl ⟨ψ, hψ, rfl, q', hq', hq'2, rfl⟩, by rw [hq'w]; exact hget', fun u hu => ?_⟩
          have := phi_op_domAtW hP hb hr hψ hq' (hq'2 ▸ hpb) (hq'2 ▸ hpr) hu
          rwa [hq'2] at this
        · have hno : ∀ x, o = .var x → x ∉ blk.phis.map (·.dst) := fun x hx hm => by
            obtain ⟨ψ, hψ, hψx⟩ := List.mem_map.mp hm
            exact hop ⟨ψ, hψ, by rw [hx, hψx]⟩
          refine ⟨o, .inr ⟨hno, rfl⟩, ?_, fun u hu => ?_⟩
          · cases o with
            | imm _ _ => rfl
            | var x => exact enter_get he x (hno x rfl)
          · rcases hsx u hu with hpar | ⟨bl', hbl', hphi | ⟨j, hj, -⟩⟩ | ⟨d, hne, hanc, hdef⟩
            · exact .inl hpar
            · obtain rfl : bl' = blk.skel := Option.some.inj (hbl'.symm.trans hbs)
              exact absurd (by simpa [H.HBlock.skel] using hphi) (hno u hu)
            · exact absurd hj (Nat.not_lt_zero _)
            · exact domAt_endW hpb ((Steps.DomTree.anc_of_edge (hPreWith_valid hP) hpr hedge hanc).resolve_left hne) hdef
      rcases hinc q hq ⟨pb, hpb, hsucc⟩ t ht with heq | ⟨y, hy, hly⟩
      · exact ⟨w, hget, by rw [hot, ← heq]; exact hqw⟩
      · obtain ⟨val, h1, h2⟩ := ha q.2 rfl pb hpb y t hly (phi_op_domAtW hP hb hr hφ hq hpb hpr hy) hts
        rw [hy] at hqw
        obtain rfl : w = val := Option.some.inj (hqw.symm.trans h1)
        exact ⟨w, hget, by rw [hot]; exact h2⟩
  · have hanc := (domAt_phi hU hPv).mp hv
    have hnp : ∀ u, DomAt f.skel T ba 0 u → u ∉ blk.phis.map (·.dst) := fun u hu hup =>
      hba (Steps.DomTree.anc_antisymm hroot hre hanc ((domAt_phi hU ⟨blk.skel, hbs, hup⟩).mp hu))
    refine hpred ba hba hanc (hnp _ ((domAt_phi hU hPv).mpr .refl)) (fun x hxo => hnp x (hsx x hxo))
      fun p pb hpb hpr hanc' => ?_
    obtain ⟨e₁, hroot', hre'⟩ := root_ancW hP hpb hpr
    have hvp : DomAt f.skel T p pb.body.length φ.dst := (domAt_phi hU hPv).mpr hanc'
    exact ⟨hvp, fun x hxo => domAt_after_entry hU hroot' hre' hPv hvp (hsx x hxo)⟩

/-- Entering a block: the point before its first statement.  An entry located above the block holds at the end of the
    predecessor and the phis of the block bind neither `v` nor the alias; one located at the entry of the block is bound by
    its phi to the value of the alias. -/
theorem alias_zero (hP : hPre f = true) (hW : Located f L) {structs : List (String × List Ty)} {env env₁ : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInv f structs env prev b) (ha : AliasBlk f L env prev)
    (he : H.enter structs env prev blk = some env₁) : AliasPoint f L b 0 env₁ :=
  alias_zeroW hP hW.toW hb hi ha he

theorem alias_succW {structs : List (String × List Ty)} {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vals : List H.Val}
    (hα : AliasPointW f T L b k e) (hbv : H.bindVals structs e s.dsts vals = some e₁) (hid : CompletesW f T L b k s e₁) :
    AliasPointW f T L b (k + 1) e₁ := by
  intro v o hl hv hx
  by_cases hd : v ∈ s.dsts.map (·.1) ∨ ∃ x, o = .var x ∧ x ∈ s.dsts.map (·.1)
  · exact hid v o hl hd hv hx
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
  have hvn : v ∉ s.dsts.map (·.1) := fun h => hd (.inl h)
  have hxn : ∀ x, o = .var x → x ∉ s.dsts.map (·.1) := fun x hxo h => hd (.inr ⟨x, hxo, h⟩)
  obtain ⟨val, h1, h2⟩ := hα v o hl ((domAt_succ hbs hss hv).resolve_right hvn)
    fun x hxo => (domAt_succ hbs hss (hx x hxo)).resolve_right (hxn x hxo)
  have hon : H.evalOp e₁ o = H.evalOp e o := by
    cases o with
    | imm _ _ => rfl
    | var x => exact hframe x (hxn x rfl)
  exact ⟨val, by rw [hframe v hvn]; exact h1, by rw [hon]; exact h2⟩

/-- A statement of the block: from the point before it to the point after it.  The entries the statement completes hold by
    `hid`; the others are neither defined nor redefined by it. -/
theorem alias_succ {structs : List (String × List Ty)} {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vals : List H.Val}
    (hα : AliasPoint f L b k e) (hbv : H.bindVals structs e s.dsts vals = some e₁) (hid : Completes f L b k s e₁) :
    AliasPoint f L b (k + 1) e₁ :=
  alias_succW hb hs hα hbv hid

theorem entry_not_definedW (hP : hPreWith f.skel T = true) {ba v : Nat} {o : Operand} (hE : AtEnterW f T L ba v o)
    {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) (hv : DomAt f.skel T b (k + 1) v) :
    ¬ (v ∈ s.dsts.map (·.1) ∨ ∃ x, o = .var x ∧ x ∈ s.dsts.map (·.1)) := by
  obtain ⟨bl, φ, hbl, hφ, rfl, hsx, -⟩ := hE
  have hU := uniqueDefs_ofW hP
  have hPv := phiAt_of_hblock hbl hφ
  rintro (hvs | ⟨x, rfl, hxs⟩)
  · exact hPv.not_stmt hU (stmtAt_of_hblock hb hs hvs)
  rcases (domAt_stmt hU (stmtAt_of_hblock hb hs hxs)).mp (hsx x rfl) with ⟨-, hk⟩ | ⟨hne, hanc⟩
  · exact Nat.not_lt_zero _ hk
  obtain ⟨e₀, hroot, hre⟩ := root_ancW hP hb hr
  exact hne (Steps.DomTree.anc_antisymm hroot hre ((domAt_phi hU hPv).mp hv) hanc).symm

/-- Located at a block entry, an entry is not defined by a statement after which `v` is in scope: `v` is a phi, and the
    alias is defined above the entry, which dominates the statement.  So `Completes` holds of it vacuously, and `alias_succ`
    keeps it by the frame. -/
theorem entry_not_defined (hP : hPre f = true) {ba v : Nat} {o : Operand} (hE : AtEnter f L ba v o) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) (hv : DomAt f.skel f.dom b (k + 1) v) :
    ¬ (v ∈ s.dsts.map (·.1) ∨ ∃ x, o = .var x ∧ x ∈ s.dsts.map (·.1)) :=
  entry_not_definedW hP hE hb hr hs hv

theorem completes_entryW (hP : hPreWith f.skel T = true) {v : Nat} {o : Operand}
    (hN : DefLocatedW f T v o ∨ ∃ ba, AtEnterW f T L ba v o) {structs : List (String × List Ty)} {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vals : List H.Val} (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hid : ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v → ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w)
    (hd : v ∈ s.dsts.map (·.1) ∨ ∃ x, o = .var x ∧ x ∈ s.dsts.map (·.1)) (hv : DomAt f.skel T b (k + 1) v) :
    ∃ val, e₁[v]? = some val ∧ H.evalOp e₁ o = some val := by
  obtain ⟨ba, ka, bl, sv, hbl, hsv, hvm, hdx⟩ | ⟨ba, hE⟩ := hN
  swap
  · exact absurd hd (entry_not_definedW hP hE hb hr hs hv)
  have hU := uniqueDefs_ofW hP
  obtain ⟨e₀, hroot, hre⟩ := root_ancW hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  have hSv := stmtAt_of_hblock hbl hsv hvm
  have hrba : (T.reach.find? ba).isSome = true := by
    rcases (domAt_stmt hU hSv).mp hv with ⟨rfl, -⟩ | ⟨-, hanc⟩
    · exact hr
    · exact valid_anc_reach (hPreWith_valid hP) hanc (by rw [skel_block?, hb]; rfl) hr
  by_cases hvs : v ∈ s.dsts.map (·.1)
  · obtain ⟨rfl, rfl⟩ := hSv.unique hU (stmtAt_of_hblock hb hs hvs)
    obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
    obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hvs
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd'
    obtain ⟨w, hw, hew⟩ := hid j (by rw [hj]; rfl)
    have hon : H.evalOp e₁ o = H.evalOp e o := by
      cases o with
      | imm _ _ => rfl
      | var x =>
        exact hframe x fun hxm => Before.irrefl ((domAt_stmt hU (stmtAt_of_hblock hb hs hxm)).mp (hdx hrba x rfl))
    exact ⟨w, bind_nth hbv (stmt_dsts_nodupW hP hb hs) hj hw, by rw [hon]; exact hew⟩
  · obtain ⟨x, rfl, hxs⟩ := hd.resolve_left hvs
    exact (no_clobber_stmt hU hroot hre hSv (stmtAt_of_hblock hb hs hxs) ((domAt_succ hbs hss hv).resolve_right hvs)
      (hdx hrba x rfl)).elim

/-- What a statement completes of one entry located at `v`'s definition or at a block entry, from what it produces (whatever
    produced it): the result `j` that is the aliased value is the alias's value. -/
theorem completes_entry (hP : hPre f = true) {v : Nat} {o : Operand} (hN : DefLocated f v o ∨ ∃ ba, AtEnter f L ba v o)
    {structs : List (String × List Ty)} {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vals : List H.Val}
    (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hid : ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v → ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w)
    (hd : v ∈ s.dsts.map (·.1) ∨ ∃ x, o = .var x ∧ x ∈ s.dsts.map (·.1)) (hv : DomAt f.skel f.dom b (k + 1) v) :
    ∃ val, e₁[v]? = some val ∧ H.evalOp e₁ o = some val :=
  completes_entryW hP (hN.imp_left DefLocated.toW) hb hr hs hbv hid hd hv

theorem completes_of_idxW (hP : hPreWith f.skel T = true) (hN : LocatedMixW f T L) {structs : List (String × List Ty)}
    {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vals : List H.Val} (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hid : ∀ v o, L.lookup v = some o → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w) : CompletesW f T L b k s e₁ :=
  fun v o hl hd hv _ => completes_entryW hP (hN v o hl) hb hr hs hbv (hid v o hl) hd hv

/-- Located at `v`'s definition or at a block entry, what a statement completes, from what it produces. -/
theorem completes_of_idx (hP : hPre f = true) (hN : LocatedMix f L) {structs : List (String × List Ty)} {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vals : List H.Val} (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hid : ∀ v o, L.lookup v = some o → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w) : Completes f L b k s e₁ :=
  completes_of_idxW hP hN.toW hb hr hs hbv hid

/-- What a statement completes of an entry `v ↦ x` whose alias `x` it defines after `v` is in scope (`v` is not one of its
    results): `v` keeps its value, which the statement gives to `x`.  The obligation is indexed by the result `j` that is `x`. -/
theorem completes_tgt (hP : hPre f = true) {v x : Nat} {structs : List (String × List Ty)} {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vals : List H.Val}
    (hbv : H.bindVals structs e s.dsts vals = some e₁) (hxs : x ∈ s.dsts.map (·.1)) (hvs : v ∉ s.dsts.map (·.1))
    (hid : ∀ j : Nat, (s.dsts[j]?).map (·.1) = some x → ∃ w, vals[j]? = some w ∧ e[v]? = some w) :
    ∃ val, e₁[v]? = some val ∧ H.evalOp e₁ (.var x) = some val := by
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
  obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hxs
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd'
  obtain ⟨w, hw, hew⟩ := hid j (by rw [hj]; rfl)
  exact ⟨w, by rw [hframe v hvs]; exact hew, bind_nth hbv (stmt_dsts_nodup hP hb hs) hj hw⟩

theorem alias_succ_idxW (hP : hPreWith f.skel T = true) (hN : LocatedMixW f T L) {structs : List (String × List Ty)}
    {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vals : List H.Val} (hα : AliasPointW f T L b k e)
    (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hid : ∀ v o, L.lookup v = some o → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w) : AliasPointW f T L b (k + 1) e₁ :=
  alias_succW hb hs hα hbv (completes_of_idxW hP hN hb hr hs hbv hid)

/-- `alias_succ` located at `v`'s definition, the obligation indexed by the results of the statement. -/
theorem alias_succ_idx (hP : hPre f = true) (hN : LocatedMix f L) {structs : List (String × List Ty)} {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vals : List H.Val} (hα : AliasPoint f L b k e)
    (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hid : ∀ v o, L.lookup v = some o → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w) : AliasPoint f L b (k + 1) e₁ :=
  alias_succ_idxW hP hN.toW hb hr hs hα hbv hid

theorem alias_edgeW {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) {e : HEnv}
    (hα : AliasPointW f T L b blk.body.length e) : AliasBlkW f T L e (some b) := by
  intro p hp pb hpb
  cases hp
  obtain rfl : blk = pb := Option.some.inj (hb.symm.trans hpb)
  exact hα

/-- The end of a block: the entry condition of its successors. -/
theorem alias_edge {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) {e : HEnv}
    (hα : AliasPoint f L b blk.body.length e) : AliasBlk f L e (some b) :=
  alias_edgeW hb hα

theorem aliasOp_agreeW {b k : Nat} {e : HEnv} (hα : AliasPointW f T L b k e) {o : Operand}
    (hdom : ∀ u, o = .var u → DomAt f.skel T b k u)
    (hcov : ∀ u x, o = .var u → L.lookup u = some (.var x) → DomAt f.skel T b k x) :
    H.evalOp e (aliasOp L o) = H.evalOp e o :=
  evalOp_aliasOp fun u t hu hl => hα u t hl (hdom u hu) fun x hx => hcov u x hu (by subst hx; exact hl)

theorem aliasOp_agree {b k : Nat} {e : HEnv} (hα : AliasPoint f L b k e) {o : Operand}
    (hdom : ∀ u, o = .var u → DomAt f.skel f.dom b k u)
    (hcov : ∀ u x, o = .var u → L.lookup u = some (.var x) → DomAt f.skel f.dom b k x) :
    H.evalOp e (aliasOp L o) = H.evalOp e o :=
  aliasOp_agreeW hα hdom hcov

theorem stmt_agreeW (hP : hPreWith f.skel T = true) (hC : CoveredW f T L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    (hα : AliasPointW f T L b k e) : ∀ o ∈ s.inst.ops, H.evalOp e (aliasOp L o) = H.evalOp e o :=
  fun o ho => aliasOp_agreeW hα (fun u hu => ops_domAtW hP hb hr hs o (by rw [← HInst.ops_eq_args]; exact ho) u hu)
    fun u x hu hl => (hC u x hl b blk hb hr).1 k s hs (hu ▸ ho)

/-- The operands a statement reads are the same through the aliases. -/
theorem stmt_agree (hP : hPre f = true) (hC : Covered f L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    (hα : AliasPoint f L b k e) : ∀ o ∈ s.inst.ops, H.evalOp e (aliasOp L o) = H.evalOp e o :=
  stmt_agreeW hP hC hb hr hs hα

theorem term_agreeW (hP : hPreWith f.skel T = true) (hC : CoveredW f T L) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true) {e : HEnv}
    (hα : AliasPointW f T L b blk.body.length e) :
    ∀ o ∈ blk.term.ops, H.evalOp e (aliasOp L o) = H.evalOp e o :=
  fun o ho => aliasOp_agreeW hα (fun u hu => term_ops_domAtW hP hb hr o ho u hu)
    fun u x hu hl => (hC u x hl b blk hb hr).2.1 (hu ▸ ho)

/-- The operands the terminator reads are the same through the aliases. -/
theorem term_agree (hP : hPre f = true) (hC : Covered f L) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} (hα : AliasPoint f L b blk.body.length e) :
    ∀ o ∈ blk.term.ops, H.evalOp e (aliasOp L o) = H.evalOp e o :=
  term_agreeW hP hC hb hr hα

theorem phi_agreeW (hP : hPreWith f.skel T = true) (hC : CoveredW f T L) {structs : List (String × List Ty)} {env : HEnv}
    {p b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hi : BlockInvW f T structs env (some p) b)
    (ha : AliasBlkW f T L env (some p)) :
    ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, some p = some q.2 →
      H.evalOp env (aliasOp L q.1) = H.evalOp env q.1 := by
  intro φ hφ q hq hq2
  have hq2' : q.2 = p := (Option.some.inj hq2).symm
  refine evalOp_aliasOp fun u t hqo hl => ?_
  obtain ⟨-, hr, hpr, hedge, -⟩ := hi
  obtain ⟨pb, hpb, -⟩ := edge_skel.mp hedge
  have hdu : DomAt f.skel T p pb.body.length u := by
    have := phi_op_domAtW hP hb hr hφ hq (by rw [hq2']; exact hpb) (by rw [hq2']; exact hpr) hqo
    rwa [hq2'] at this
  refine ha p rfl pb hpb u t hl hdu fun x hx => ?_
  have := (hC u x (by subst hx; exact hl) b blk hb hr).2.2 φ hφ q hq hqo pb (by rw [hq2']; exact hpb)
    (by rw [hq2']; exact hpr)
  rwa [hq2'] at this

/-- The operand a phi takes from the predecessor is the same through the aliases. -/
theorem phi_agree (hP : hPre f = true) (hC : Covered f L) {structs : List (String × List Ty)} {env : HEnv}
    {p b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hi : BlockInv f structs env (some p) b)
    (ha : AliasBlk f L env (some p)) :
    ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, some p = some q.2 →
      H.evalOp env (aliasOp L q.1) = H.evalOp env q.1 :=
  phi_agreeW hP hC hb hi ha

/-- Entering a block, its phis aliased take the values they took (for any validated `T`). -/
theorem enter_mapW (hP : hPreWith f.skel T = true) (hC : CoveredW f T L) {structs : List (String × List Ty)} {env : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInvW f T structs env prev b) (ha : AliasBlkW f T L env prev) :
    H.enter structs env prev (mapBlock L blk) = H.enter structs env prev blk := by
  rw [enter_phiVals, enter_phiVals]
  have hphis : (mapBlock L blk).phis = blk.phis.map (mapPhi (aliasOp L)) := rfl
  rw [hphis]
  have hagree : ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, prev = some q.2 →
      H.evalOp env (aliasOp L q.1) = H.evalOp env q.1 := by
    intro φ hφ q hq hp
    cases prev with
    | none => cases hp
    | some p => exact phi_agreeW hP hC hb hi ha φ hφ q hq hp
  rw [phiVals_mapOps' prev blk.phis hagree]
  simp [List.map_map, Function.comp_def, mapPhi]

/-- Entering a block, its phis aliased take the values they took. -/
theorem enter_map (hP : hPre f = true) (hC : Covered f L) {structs : List (String × List Ty)} {env : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInv f structs env prev b) (ha : AliasBlk f L env prev) :
    H.enter structs env prev (mapBlock L blk) = H.enter structs env prev blk :=
  enter_mapW hP hC hb hi ha

/-! ### `AtEnter` as a check -/

theorem atEnter_of_B (hP : hPre f = true) {v : Nat} {o : Operand}
    (h : atEnterB f (Steps.defsOf f.skel) f.dom L v o = true) : ∃ ba, AtEnter f L ba v o := by
  unfold atEnterB at h
  obtain ⟨b, hbm, h⟩ := List.any_eq_true.mp h
  obtain ⟨φ, hφ, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hdst, hsc⟩, hall⟩ := h
  refine ⟨b.id, b, φ, hblock?_of_mem hP hbm, hφ, hdst, fun x hx => ?_, fun q hq ⟨pblk, hpb, hsucc⟩ t ht => ?_⟩
  · subst hx
    exact Steps.useOk_sound (hPre_ids hP) hsc
  · have hpm : pblk ∈ f.blocks := List.mem_of_find?_eq_some hpb
    have hid : pblk.id = q.2 := by simpa using List.find?_some hpb
    have hp := List.all_eq_true.mp hall pblk hpm
    have hc : pblk.term.succs.contains b.id = true := by simp [hsucc]
    rw [hc, Bool.not_true, Bool.false_or] at hp
    have hq' := List.all_eq_true.mp hp q hq
    simp only [hid, bne_self_eq_false, Bool.false_or] at hq'
    have htm : t ∈ enterOps b q.2 o := by
      rcases ht with ⟨ψ, hψ, rfl, q', hq', hq'2, rfl⟩ | ⟨hno, rfl⟩
      · have hany : (b.phis.any (·.dst == ψ.dst)) = true := List.any_eq_true.mpr ⟨ψ, hψ, by simp⟩
        simp only [enterOps, hany, ↓reduceIte, List.mem_flatMap]
        exact ⟨ψ, hψ, by simp only [beq_self_eq_true, ↓reduceIte, List.mem_map, List.mem_filter, beq_iff_eq]; exact ⟨q', ⟨hq', hq'2⟩, rfl⟩⟩
      · cases t with
        | imm _ _ => simp [enterOps]
        | var x =>
          have hany : (b.phis.any (·.dst == x)) = false := List.any_eq_false.mpr fun ψ hψ hd =>
            hno x rfl (List.mem_map.mpr ⟨ψ, hψ, by simpa using hd⟩)
          simp [enterOps, hany]
    have hs := List.all_eq_true.mp hq' t htm
    unfold sameOpB at hs
    rcases Bool.or_eq_true_iff.mp hs with he | he
    · exact .inl (by simpa using he)
    · right
      cases hq1 : q.1 with
      | imm _ _ => rw [hq1] at he; cases he
      | var y => rw [hq1] at he; exact ⟨y, rfl, by simpa using he⟩

/-- `atEnterBM` implies `AtEnterW` for any validated dominator tree `T`. -/
theorem atEnter_of_BMW (hP : hPreWith f.skel T = true) {v : Nat} {o : Operand}
    (h : atEnterBM f.blockMap (phiMap f) (Steps.defsOf f.skel) T (Steps.NatMap.ofList L) v o = true) :
    ∃ ba, AtEnterW f T L ba v o := by
  unfold atEnterBM at h
  cases hpm : (phiMap f).find? v with
  | none => simp [hpm] at h
  | some p =>
    obtain ⟨b, φ⟩ := p
    simp only [hpm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hdst, hsc⟩, hall⟩ := h
    obtain ⟨hbm, hφ, _⟩ := phiMap_mem hpm
    have hblk : f.block? b.id = some b := by
      have hn : (f.blocks.map (·.id)).Nodup := by
        have := hPreWith_ids hP
        simpa [skel_blocks, List.map_map, Function.comp_def, H.HBlock.skel] using this
      exact find?_of_nodup_mem (fun blk : HBlock => blk.id) hn hbm
    refine ⟨b.id, b, φ, hblk, hφ, hdst, fun x hx => ?_, fun q hq ⟨pblk, hpb, hsucc⟩ t ht => ?_⟩
    · subst hx
      exact Steps.useOk_sound (hPreWith_ids hP) hsc
    · have hq' := List.all_eq_true.mp hall q hq
      have hbmq : f.blockMap.find? q.2 = some pblk := (HFunc.blockMap_find? f q.2).trans hpb
      have hsc' : pblk.term.succs.contains b.id = true := List.contains_iff_mem.mpr hsucc
      simp only [hbmq, hsc', Bool.not_true, Bool.false_or] at hq'
      have htm : t ∈ enterOps b q.2 o := by
        rcases ht with ⟨ψ, hψ, rfl, q', hq', hq'2, rfl⟩ | ⟨hno, rfl⟩
        · have hany : (b.phis.any (·.dst == ψ.dst)) = true := List.any_eq_true.mpr ⟨ψ, hψ, by simp⟩
          simp only [enterOps, hany, ↓reduceIte, List.mem_flatMap]
          exact ⟨ψ, hψ, by simp only [beq_self_eq_true, ↓reduceIte, List.mem_map, List.mem_filter, beq_iff_eq]; exact ⟨q', ⟨hq', hq'2⟩, rfl⟩⟩
        · cases t with
          | imm _ _ => simp [enterOps]
          | var x =>
            have hany : (b.phis.any (·.dst == x)) = false := List.any_eq_false.mpr fun ψ hψ hd =>
              hno x rfl (List.mem_map.mpr ⟨ψ, hψ, by simpa using hd⟩)
            simp [enterOps, hany]
      have hs := List.all_eq_true.mp hq' t htm
      rw [sameOpBM_eq] at hs
      unfold sameOpB at hs
      rcases Bool.or_eq_true_iff.mp hs with he | he
      · exact .inl (by simpa using he)
      · right
        cases hq1 : q.1 with
        | imm _ _ => rw [hq1] at he; cases he
        | var y => rw [hq1] at he; exact ⟨y, rfl, by simpa using he⟩

theorem atEnter_of_BM (hP : hPre f = true) {v : Nat} {o : Operand}
    (h : atEnterBM f.blockMap (phiMap f) (Steps.defsOf f.skel) f.dom (Steps.NatMap.ofList L) v o = true) :
    ∃ ba, AtEnter f L ba v o :=
  atEnter_of_BMW hP h

end inv

/-! ## The simulation -/

/-- What the simulation needs of its relation `R`: the primitives respect it (`fund`); the call relations it is stated for
    (`CallOk`); an invariant `V` of the environment and the state of the input's run, which holds of the inputs `FuncSimAt`
    relates (`init`) and is kept by a statement (`step`), a call (`call`) and entering a block (`enter`) (a goto keeps the
    state and the environment); how a statement or a call advances the state (`adv`); and what a call of the relations of
    `CallOk` keeps (`CallF` of its arguments, its state, its results and the state it returns in, `callF`; nothing by
    default).  The client is given all three. -/
structure SimInv (c : H.Ctx) (I : ExecutionEnv) where
  R : Rel (HLang c I)
  fund : R.Fund
  CallOk : CallRel (HLang c I) → Prop
  V : HEnv → H.State → Prop
  adv : H.State → H.State → Prop
  init : ∀ {ρ : R.W} {st' st : H.State} {args' args : List H.Val} {ps : List (Nat × Ty)} {env : HEnv},
    R.st ρ st' st → List.Forall₂ (R.val ρ) args' args → H.bindVals c.structs {} ps args = some env → V env st
  step : ∀ {e e₁ : HEnv} {st st₁ : H.State} {s : HStmt} {vals : List H.Val}, V e st →
    HStep c I e st s (.ok vals st₁) → H.bindVals c.structs e s.dsts vals = some e₁ → V e₁ st₁ ∧ adv st st₁
  call : ∀ {C : CallRel (HLang c I)} {e e₁ : HEnv} {st st₁ : H.State} {g : String} {as : List Operand}
    {vs rs : List H.Val} {ds : List (Nat × Ty)}, CallOk C → V e st → as.mapM (H.evalOp e) = some vs →
    C g vs st (.ret rs st₁) → H.bindVals c.structs e ds rs = some e₁ → V e₁ st₁ ∧ adv st st₁
  enter : ∀ {e e₁ : HEnv} {st : H.State} {prev : Option Nat} {blk : HBlock}, V e st →
    H.enter c.structs e prev blk = some e₁ → V e₁ st
  CallF : List H.Val → H.State → List H.Val → H.State → Prop := fun _ _ _ _ => True
  callF : ∀ {C : CallRel (HLang c I)} {e : HEnv} {st st₁ : H.State} {g : String} {as : List Operand}
    {vs rs : List H.Val}, CallOk C → V e st → as.mapM (H.evalOp e) = some vs → C g vs st (.ret rs st₁) →
    CallF vs st rs st₁ := by intros; trivial

/-- `Rel.eqSub`: any calls, no invariant. -/
def SimInv.eqSub (c : H.Ctx) (I : ExecutionEnv) : SimInv c I where
  R := Rel.eqSub (HLang c I)
  fund := fundH c I
  CallOk _ := True
  V _ _ := True
  adv _ _ := True
  init _ _ _ := trivial
  step _ _ _ := ⟨trivial, trivial⟩
  call _ _ _ _ _ := ⟨trivial, trivial⟩
  enter _ _ := trivial

/-- `BodyClient` (below) at the relation of `S`: the fact `P b k e st` reads the state too, and each field is given the
    invariant `S.V e st` and, where the state changes (`stepOk`, `stepCall`), the invariant after it (`S.V e₁ st'`) and how the state
    advances (`S.adv st st'`), and at a call what `S` says the call keeps (`S.CallF`). -/
structure BodyClientV (f : HFunc) (L : List (Nat × Operand)) (c : H.Ctx) (I : ExecutionEnv) (S : SimInv c I) where
  P : Nat → Nat → HEnv → H.State → Prop
  stepOk : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val},
    f.block? b = some blk → (f.dom.reach.find? b).isSome = true → blk.body[k]? = some s → AliasPoint f L b k e →
    S.V e st → P b k e st → HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e₁ →
    S.V e₁ st' → S.adv st st' → P b (k + 1) e₁ st'
  stepCall : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {g : String}
    {as : List Operand} {vals : List H.Val}, f.block? b = some blk → (f.dom.reach.find? b).isSome = true →
    blk.body[k]? = some s → AliasPoint f L b k e → S.V e st → P b k e st → s.inst = .base (.call g as) →
    H.bindVals c.structs e s.dsts vals = some e₁ → S.V e₁ st' → S.adv st st' →
    (∃ vs, as.mapM (H.evalOp e) = some vs ∧ S.CallF vs st vals st') → P b (k + 1) e₁ st'
  hidStep : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val},
    f.block? b = some blk → (f.dom.reach.find? b).isSome = true → blk.body[k]? = some s → AliasPoint f L b k e →
    S.V e st → P b k e st → HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e₁ →
    Completes f L b k s e₁
  hidCall : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st : H.State} {g : String} {as : List Operand}
    {vals : List H.Val}, f.block? b = some blk → (f.dom.reach.find? b).isSome = true → blk.body[k]? = some s →
    AliasPoint f L b k e → S.V e st → P b k e st → s.inst = .base (.call g as) →
    H.bindVals c.structs e s.dsts vals = some e₁ → Completes f L b k s e₁

/-- `Client` (below) at the relation of `S`: the entry fact `Pb env st prev b` reads the state too. -/
structure ClientV (f : HFunc) (L : List (Nat × Operand)) (c : H.Ctx) (I : ExecutionEnv) (S : SimInv c I)
    extends BodyClientV f L c I S where
  Pb : HEnv → H.State → Option Nat → Nat → Prop
  zero : ∀ {env env₁ : HEnv} {st : H.State} {prev : Option Nat} {b : Nat} {blk : HBlock}, f.block? b = some blk →
    BlockInv f c.structs env prev b → AliasBlk f L env prev → S.V env st → Pb env st prev b →
    H.enter c.structs env prev blk = some env₁ → P b 0 env₁ st
  edge : ∀ {b : Nat} {blk : HBlock} {e : HEnv} {st : H.State} {dest : Nat}, f.block? b = some blk →
    (f.dom.reach.find? b).isSome = true → AliasPoint f L b blk.body.length e → S.V e st → P b blk.body.length e st →
    H.stepTerm I e st blk.term = .goto dest → Pb e st (some b) dest
  init : ∀ {blk : HBlock} {args : List H.Val} {env : HEnv} {st : H.State}, f.blocks.head? = some blk →
    H.bindVals c.structs {} f.params args = some env → S.V env st → Pb env st none blk.id

/-- What a checker adds to the aliases along the statements of a block: its fact `P b k` at the point before statement `k`
    of block `b`, kept by a statement that gives values (`stepOk`) and by a call that returns (`stepCall`), and from which
    a statement completes the entries it is the location of (`hidStep`, `hidCall`). -/
structure BodyClient (f : HFunc) (L : List (Nat × Operand)) (c : H.Ctx) (I : ExecutionEnv) where
  /-- The fact at the point before statement `k` of block `b`. -/
  P : Nat → Nat → HEnv → Prop
  /-- A statement that gives values keeps it. -/
  stepOk : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val},
    f.block? b = some blk → (f.dom.reach.find? b).isSome = true → blk.body[k]? = some s → AliasPoint f L b k e →
    P b k e → HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e₁ → P b (k + 1) e₁
  /-- A call that returns keeps it, whatever it returns. -/
  stepCall : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {g : String} {as : List Operand}
    {vals : List H.Val}, f.block? b = some blk → (f.dom.reach.find? b).isSome = true → blk.body[k]? = some s →
    AliasPoint f L b k e → P b k e → s.inst = .base (.call g as) → H.bindVals c.structs e s.dsts vals = some e₁ →
    P b (k + 1) e₁
  /-- A statement that gives values completes the entries it defines (`Completes`; from the values it produces,
      `completes_of_idx`). -/
  hidStep : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val},
    f.block? b = some blk → (f.dom.reach.find? b).isSome = true → blk.body[k]? = some s → AliasPoint f L b k e →
    P b k e → HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e₁ → Completes f L b k s e₁
  /-- The same for a call, whatever it returns. -/
  hidCall : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {g : String} {as : List Operand}
    {vals : List H.Val}, f.block? b = some blk → (f.dom.reach.find? b).isSome = true → blk.body[k]? = some s →
    AliasPoint f L b k e → P b k e → s.inst = .base (.call g as) → H.bindVals c.structs e s.dsts vals = some e₁ →
    Completes f L b k s e₁

/-- What a checker adds to the aliases along a run: `BodyClient`, and its fact `Pb e prev b` on entering block `b` from `prev`
    (before its phis), which gives `P b 0` after the phis (`zero`), follows from `P` at the end of a block that goes to `b`
    (`edge`), and holds at the entry block (`init`). -/
structure Client (f : HFunc) (L : List (Nat × Operand)) (c : H.Ctx) (I : ExecutionEnv) extends BodyClient f L c I where
  /-- The fact on entering block `b` from `prev`, before its phis. -/
  Pb : HEnv → Option Nat → Nat → Prop
  /-- Entering a block: the fact before its first statement. -/
  zero : ∀ {env env₁ : HEnv} {prev : Option Nat} {b : Nat} {blk : HBlock}, f.block? b = some blk →
    BlockInv f c.structs env prev b → AliasBlk f L env prev → Pb env prev b → H.enter c.structs env prev blk = some env₁ →
    P b 0 env₁
  /-- The end of a block that goes to `dest`: the entry fact of `dest`. -/
  edge : ∀ {b : Nat} {blk : HBlock} {e : HEnv} {st : H.State} {dest : Nat}, f.block? b = some blk →
    (f.dom.reach.find? b).isSome = true → AliasPoint f L b blk.body.length e → P b blk.body.length e →
    H.stepTerm I e st blk.term = .goto dest → Pb e (some b) dest
  /-- The entry block, the parameters bound. -/
  init : ∀ {blk : HBlock} {args : List H.Val} {env : HEnv}, f.blocks.head? = some blk →
    H.bindVals c.structs {} f.params args = some env → Pb env none blk.id

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)}

/-- A state-free client is one at any relation: it ignores the invariant and the advance of the state. -/
def BodyClient.toVAt (S : SimInv c I) (K : BodyClient f L c I) : BodyClientV f L c I S where
  P b k e _ := K.P b k e
  stepOk hb hr hs hα _ hK h hbv _ _ := K.stepOk hb hr hs hα hK h hbv
  stepCall hb hr hs hα _ hK hi hbv _ _ _ := K.stepCall hb hr hs hα hK hi hbv
  hidStep hb hr hs hα _ hK h hbv := K.hidStep hb hr hs hα hK h hbv
  hidCall hb hr hs hα _ hK hi hbv := K.hidCall hb hr hs hα hK hi hbv

/-- A state-free client is one at any relation. -/
def Client.toVAt (S : SimInv c I) (K : Client f L c I) : ClientV f L c I S where
  toBodyClientV := K.toBodyClient.toVAt S
  Pb e _ := K.Pb e
  zero hb hi ha _ hpb he := K.zero hb hi ha hpb he
  edge hb hr hα _ hK ht := K.edge hb hr hα hK ht
  init hb hp _ := K.init hb hp

/-- The statements of a block with the aliases substituted run as the original, from a point where the aliases, the
    invariant and the client's fact hold, and they hold at the end. -/
theorem body_mapV {S : SimInv c I} {C : CallRel (HLang c I)} (hP : hPre f = true) (hC : Covered f L)
    (K : BodyClientV f L c I S) (hCk : S.CallOk C) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State}
      {o : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → AliasPoint f L b k e → S.V e st → K.P b k e st →
      ExecBodyO (HLang c I) C e (l.map (HStmt.mapOps (aliasOp L))) st o →
      ExecBodyO (HLang c I) C e l st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ →
        AliasPoint f L b (k + l.length) e₂ ∧ S.V e₂ st₂ ∧ K.P b (k + l.length) e₂ st₂
  | [], k, post, e, st, o, hd, hα, hV, hK, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.nil, fun e₂ st₂ h' => by
      obtain ⟨rfl, rfl⟩ := BOut.cont.inj h'
      simpa using ⟨hα, hV, hK⟩⟩
  | s :: rest, k, post, e, st, o, hd, hα, hV, hK, h => by
    simp only [List.map_cons] at h
    have hsk : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have hag := stmt_agree hP hC hb hr hsk hα
    have hlen : k + 1 + rest.length = k + (s :: rest).length := by simp; omega
    rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
        ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
    · have hs' : HStep c I e st s (.ok vs st₁) := hstep_mapOps hag hs
      have hbv' : H.bindVals c.structs e s.dsts vs = some e₁ := hbv
      obtain ⟨hV₁, hadv⟩ := S.step hV hs' hbv'
      have hα₁ := alias_succ hb hsk hα hbv' (K.hidStep hb hr hsk hα hV hK hs' hbv')
      obtain ⟨hr', hend⟩ :=
        body_mapV hP hC K hCk hb hr rest hd' hα₁ hV₁ (K.stepOk hb hr hsk hα hV hK hs' hbv' hV₁ hadv) hrr
      exact ⟨.step hs' hbv' hr', fun e₂ st₂ h' => by rw [← hlen]; exact hend e₂ st₂ h'⟩
    · exact ⟨.halt (hstep_mapOps hag hs), fun _ _ h' => by cases h'⟩
    · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (aliasOp L) as₀
          (fun o ho => hag o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      have hbv' : H.bindVals c.structs e s.dsts rs = some e₁ := hbv
      obtain ⟨hV₁, hadv⟩ := S.call hCk hV ha' hc hbv'
      have hα₁ := alias_succ hb hsk hα hbv' (K.hidCall hb hr hsk hα hV hK hsi hbv')
      obtain ⟨hr', hend⟩ :=
        body_mapV hP hC K hCk hb hr rest hd' hα₁ hV₁
          (K.stepCall hb hr hsk hα hV hK hsi hbv' hV₁ hadv ⟨vs, ha', S.callF hCk hV ha' hc⟩) hrr
      exact ⟨.call (hSyn_call.mpr hsi) ha' hc hbv' hr', fun e₂ st₂ h' => by rw [← hlen]; exact hend e₂ st₂ h'⟩
    · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (aliasOp L) as₀
          (fun o ho => hag o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      exact ⟨.callHalt (hSyn_call.mpr hsi) ha' hc, fun _ _ h' => by cases h'⟩

/-- What a block state of a run of `f` has: the definedness, the aliases, the invariant and the client's entry fact. -/
def AInvV {S : SimInv c I} (K : ClientV f L c I S) (s : (HLang c I).BState) : Prop :=
  BlockInv f c.structs s.1 s.2.1 s.2.2.1 ∧ AliasBlk f L s.1 s.2.1 ∧ S.V s.1 s.2.2.2 ∧ K.Pb s.1 s.2.2.2 s.2.1 s.2.2.1

/-- One block of the output is one of the input, from the same state, and the next state has the invariant. -/
theorem oneBlock_mapV {S : SimInv c I} {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Located f L)
    (hC : Covered f L) (K : ClientV f L c I S) (hCk : S.CallOk C) {s : (HLang c I).BState} {n : Next (HLang c I)}
    (hinv : AInvV K s) (h : OneBlock (HLang c I) C (mapFunc L f) s n) :
    OneBlock (HLang c I) C f s n ∧ ∀ t, n = .next t → AInvV K t := by
  obtain ⟨env, prev, id, st⟩ := s
  obtain ⟨hbi, hal, hV, hpb⟩ := hinv
  -- the part the four cases share
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? (mapFunc L f) id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C env₁ b'.body st o →
      ∃ b, f.block? id = some b ∧ b' = mapBlock L b ∧ (HLang c I).enter env prev b = some env₁ ∧
        ExecBodyO (HLang c I) C env₁ b.body st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ →
          AliasPoint f L id b.body.length e₂ ∧ S.V e₂ st₂ ∧ K.P id b.body.length e₂ st₂ := by
    intro b' env₁ o hb he hbody
    obtain ⟨b, hb₀, rfl⟩ := block_mapFunc hb
    have hb₀' : f.block? id = some b := hb₀
    have he₀ : H.enter c.structs env prev b = some env₁ := by
      rw [← enter_map hP hC hb₀' hbi hal, enter_eq c I]; exact he
    obtain ⟨hbody', hend⟩ := body_mapV hP hC K.toBodyClientV hCk hb₀' hbi.reach b.body (k := 0) (post := [])
      (by simp) (alias_zero hP hW hb₀' hbi hal he₀) (S.enter hV he₀) (K.zero hb₀' hbi hal hV hpb he₀) hbody
    exact ⟨b, hb₀', rfl, by rw [← enter_eq c I]; exact he₀, hbody', fun e₂ st₂ h => by
      simpa using hend e₂ st₂ h⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hα, hV₂, hK⟩ := hend _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agree hP hC hb₀ hbi.reach hα)] at ht'
    have hone : OneBlock (HLang c I) C f (env, prev, id, st) (.next (_, some id, _, _)) :=
      .goto hb₀ he₀ hbody₀ ht'
    obtain ⟨hgo, rfl⟩ := hTRes_goto ht'
    exact ⟨hone, fun t ht => by
      cases ht
      exact ⟨oneBlock_inv hP hbi hone, alias_edge hb₀ hα, hV₂, K.edge hb₀ hbi.reach hα hV₂ hK hgo⟩⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    have hα := (hend _ _ rfl).1
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agree hP hC hb₀ hbi.reach hα)] at ht'
    exact ⟨.ret hb₀ he₀ hbody₀ ht', fun t ht => by cases ht⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    have hα := (hend _ _ rfl).1
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agree hP hC hb₀ hbi.reach hα)] at ht'
    exact ⟨.halt hb₀ he₀ hbody₀ ht', fun t ht => by cases ht⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, -⟩ := core hb he hbody
    exact ⟨.bodyHalt hb₀ he₀ hbody₀, fun t ht => by cases ht⟩

theorem execBlocks_mapV {S : SimInv c I} {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Located f L)
    (hC : Covered f L) (K : ClientV f L c I S) (hCk : S.CallOk C) {s : (HLang c I).BState} {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C (mapFunc L f) s o) : AInvV K s → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hinv
    obtain ⟨h₁', hnext⟩ := oneBlock_mapV hP hW hC K hCk hinv h₁
    exact .next h₁' (ih (hnext _ rfl))
  | done h₁ =>
    intro hinv
    exact .done (oneBlock_mapV hP hW hC K hCk hinv h₁).1

/-- The aliases substituted: the same behaviour, for the calls `S` is stated for, given a client. -/
theorem aliasSim_genV (S : SimInv c I) (hP : hPre f = true) (hW : Located f L) (hC : Covered f L)
    (K : ClientV f L c I S) : ∀ C, S.CallOk C → FuncSimAt (HLang c I) S.R C (mapFunc L f) f := by
  intro C hCk C' hCC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl S.fund (mapFunc L f) C C' hCC ρ args' args st' st
    o' ha hs h
  have he' : (f.blocks.map (mapBlock L)).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = mapBlock L b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  have hp' : H.bindVals c.structs {} f.params args = some env := hp
  have hV := S.init hs ha hp'
  exact ⟨og, ⟨b, env, hb, hp, execBlocks_mapV hP hW hC K hCk hr
    ⟨entry_inv hP hb hp', (fun p hp => by cases hp), hV, K.init hb hp' hV⟩⟩, hog⟩

/-! ### At `Rel.eqSub`, for a state-free client -/

/-- The statements of a block with the aliases substituted run as the original, from a point where the aliases and the
    client's fact hold, and they hold at the end. -/
theorem body_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hC : Covered f L) (K : BodyClient f L c I) {b : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State}
      {o : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → AliasPoint f L b k e → K.P b k e →
      ExecBodyO (HLang c I) C e (l.map (HStmt.mapOps (aliasOp L))) st o →
      ExecBodyO (HLang c I) C e l st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ → AliasPoint f L b (k + l.length) e₂ ∧ K.P b (k + l.length) e₂ := by
  intro l k post e st o hd hα hK h
  obtain ⟨hrun, hend⟩ := body_mapV (S := SimInv.eqSub c I) hP hC (K.toVAt (SimInv.eqSub c I)) trivial hb hr l hd hα trivial hK h
  exact ⟨hrun, fun e₂ st₂ ho => ⟨(hend e₂ st₂ ho).1, (hend e₂ st₂ ho).2.2⟩⟩

/-- What a block state of a run of `f` has: the definedness, the aliases and the client's entry fact. -/
def AInv (K : Client f L c I) (s : (HLang c I).BState) : Prop :=
  BlockInv f c.structs s.1 s.2.1 s.2.2.1 ∧ AliasBlk f L s.1 s.2.1 ∧ K.Pb s.1 s.2.1 s.2.2.1

/-- One block of the output is one of the input, from the same state, and the next state has the invariant. -/
theorem oneBlock_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Located f L) (hC : Covered f L)
    (K : Client f L c I)
    {s : (HLang c I).BState} {n : Next (HLang c I)} (hinv : AInv K s) (h : OneBlock (HLang c I) C (mapFunc L f) s n) :
    OneBlock (HLang c I) C f s n ∧ ∀ t, n = .next t → AInv K t := by
  obtain ⟨hbi, hal, hpb⟩ := hinv
  obtain ⟨h₁, hn⟩ := oneBlock_mapV (S := SimInv.eqSub c I) hP hW hC (K.toVAt (SimInv.eqSub c I)) trivial ⟨hbi, hal, trivial, hpb⟩ h
  exact ⟨h₁, fun t ht => by obtain ⟨hbi', hal', -, hpb'⟩ := hn t ht; exact ⟨hbi', hal', hpb'⟩⟩

theorem execBlocks_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Located f L) (hC : Covered f L)
    (K : Client f L c I)
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C (mapFunc L f) s o) :
    AInv K s → ExecBlocksO (HLang c I) C f s o := by
  intro ⟨hbi, hal, hpb⟩
  exact execBlocks_mapV (S := SimInv.eqSub c I) hP hW hC (K.toVAt (SimInv.eqSub c I)) trivial h ⟨hbi, hal, trivial, hpb⟩

/-- The aliases substituted: the same behaviour, for any calls, given a client. -/
theorem aliasSim_gen (hP : hPre f = true) (hW : Located f L) (hC : Covered f L) (K : Client f L c I) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f :=
  fun C => aliasSim_genV (SimInv.eqSub c I) hP hW hC (K.toVAt (SimInv.eqSub c I)) C trivial

/-! ### Entries located at block entries only -/

/-- Entries all located at block entries (`AtEnter`): a run owes nothing for them (`entry_not_defined`), so the client has no
    fact. -/
def enterClient (hP : hPre f = true) (hE : ∀ v o, L.lookup v = some o → ∃ ba, AtEnter f L ba v o) : Client f L c I where
  P _ _ _ := True
  stepOk _ _ _ _ _ _ _ := trivial
  stepCall _ _ _ _ _ _ _ := trivial
  hidStep hb hr hs _ _ _ _ := fun v o hl hd hv _ => (entry_not_defined hP (hE v o hl).choose_spec hb hr hs hv hd).elim
  hidCall hb hr hs _ _ _ _ := fun v o hl hd hv _ => (entry_not_defined hP (hE v o hl).choose_spec hb hr hs hv hd).elim
  Pb _ _ _ := True
  zero _ _ _ _ _ := trivial
  edge _ _ _ _ _ := trivial
  init _ _ := trivial

/-- Entries all located at block entries: the same behaviour, for any calls. -/
theorem enterSim (hP : hPre f = true) (hE : ∀ v o, L.lookup v = some o → ∃ ba, AtEnter f L ba v o) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f :=
  aliasSim_gen hP (fun v o hl => .inr (hE v o hl))
    (covered_of hP fun v x hl _ _ _ hb hr hv => covered_entry hP (hE v (.var x) hl).choose_spec hb hr hv x rfl)
    (enterClient hP hE)

/-- Body simulation for block-entry aliases with any validated dominator tree `T`. -/
private theorem body_map_enterW {C : CallRel (HLang c I)} {T : Steps.DomTree} (hP : hPreWith f.skel T = true)
    (hE : ∀ v o, L.lookup v = some o → ∃ ba, AtEnterW f T L ba v o) (hC : CoveredW f T L)
    {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State}
      {o : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → AliasPointW f T L b k e →
      ExecBodyO (HLang c I) C e (l.map (HStmt.mapOps (aliasOp L))) st o →
      ExecBodyO (HLang c I) C e l st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ →
        AliasPointW f T L b (k + l.length) e₂
  | [], _, _, _, _, _, _, hα, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.nil, fun e₂ st₂ h' => by obtain ⟨rfl, rfl⟩ := BOut.cont.inj h'; simpa using hα⟩
  | s :: rest, k, post, e, st, o, hd, hα, h => by
    simp only [List.map_cons] at h
    have hsk : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have hag := stmt_agreeW hP hC hb hr hsk hα
    have hlen : k + 1 + rest.length = k + (s :: rest).length := by simp; omega
    have hcomp : ∀ e₁, CompletesW f T L b k s e₁ := fun _ v o hl hd' hv _ =>
      (entry_not_definedW hP (hE v o hl).choose_spec hb hr hsk hv hd').elim
    rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
        ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
    · have hs' : HStep c I e st s (.ok vs st₁) := hstep_mapOps hag hs
      have hbv' : H.bindVals c.structs e s.dsts vs = some e₁ := hbv
      have hα₁ := alias_succW hb hsk hα hbv' (hcomp e₁)
      obtain ⟨hr', hend⟩ := body_map_enterW hP hE hC hb hr rest hd' hα₁ hrr
      exact ⟨.step hs' hbv' hr', fun e₂ st₂ h' => by rw [← hlen]; exact hend e₂ st₂ h'⟩
    · exact ⟨.halt (hstep_mapOps hag hs), fun _ _ h' => by cases h'⟩
    · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (aliasOp L) as₀
          (fun o ho => hag o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      have hbv' : H.bindVals c.structs e s.dsts rs = some e₁ := hbv
      have hα₁ := alias_succW hb hsk hα hbv' (hcomp e₁)
      obtain ⟨hr', hend⟩ := body_map_enterW hP hE hC hb hr rest hd' hα₁ hrr
      exact ⟨.call (hSyn_call.mpr hsi) ha' hc hbv' hr', fun e₂ st₂ h' => by rw [← hlen]; exact hend e₂ st₂ h'⟩
    · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (aliasOp L) as₀
          (fun o ho => hag o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      exact ⟨.callHalt (hSyn_call.mpr hsi) ha' hc, fun _ _ h' => by cases h'⟩

/-- Single-block simulation for block-entry aliases with any validated dominator tree `T`. -/
private theorem oneBlock_map_enterW {C : CallRel (HLang c I)} {T : Steps.DomTree} (hP : hPreWith f.skel T = true)
    (hE : ∀ v o, L.lookup v = some o → ∃ ba, AtEnterW f T L ba v o) (hC : CoveredW f T L)
    {s : (HLang c I).BState} {n : Next (HLang c I)}
    (hinv : BlockInvW f T c.structs s.1 s.2.1 s.2.2.1 ∧ AliasBlkW f T L s.1 s.2.1)
    (h : OneBlock (HLang c I) C (mapFunc L f) s n) :
    OneBlock (HLang c I) C f s n ∧
      ∀ t, n = .next t → BlockInvW f T c.structs t.1 t.2.1 t.2.2.1 ∧ AliasBlkW f T L t.1 t.2.1 := by
  obtain ⟨env, prev, id, st⟩ := s
  obtain ⟨hbi, hal⟩ := hinv
  have hW : LocatedW f T L := fun v o hl => .inr (hE v o hl)
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? (mapFunc L f) id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C env₁ b'.body st o →
      ∃ b, f.block? id = some b ∧ b' = mapBlock L b ∧ (HLang c I).enter env prev b = some env₁ ∧
        ExecBodyO (HLang c I) C env₁ b.body st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ →
          AliasPointW f T L id b.body.length e₂ := by
    intro b' env₁ o hb he hbody
    obtain ⟨b, hb₀, rfl⟩ := block_mapFunc hb
    have hb₀' : f.block? id = some b := hb₀
    have he₀ : H.enter c.structs env prev b = some env₁ := by
      rw [← enter_mapW hP hC hb₀' hbi hal, enter_eq c I]; exact he
    obtain ⟨hbody', hend⟩ := body_map_enterW hP hE hC hb₀' hbi.reach b.body (k := 0) (post := [])
      (by simp) (alias_zeroW hP hW hb₀' hbi hal he₀) hbody
    exact ⟨b, hb₀', rfl, by rw [← enter_eq c I]; exact he₀, hbody', fun e₂ st₂ h => by simpa using hend e₂ st₂ h⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    have hα := hend _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agreeW hP hC hb₀ hbi.reach hα)] at ht'
    have hone : OneBlock (HLang c I) C f (env, prev, id, st) (.next (_, some id, _, _)) :=
      .goto hb₀ he₀ hbody₀ ht'
    exact ⟨hone, fun t ht => by cases ht; exact ⟨oneBlock_invW hP hbi hone, alias_edgeW hb₀ hα⟩⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    have hα := hend _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agreeW hP hC hb₀ hbi.reach hα)] at ht'
    exact ⟨.ret hb₀ he₀ hbody₀ ht', fun t ht => by cases ht⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    have hα := hend _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agreeW hP hC hb₀ hbi.reach hα)] at ht'
    exact ⟨.halt hb₀ he₀ hbody₀ ht', fun t ht => by cases ht⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, -, he₀, hbody₀, -⟩ := core hb he hbody
    exact ⟨.bodyHalt hb₀ he₀ hbody₀, fun t ht => by cases ht⟩

private theorem execBlocks_map_enterW {C : CallRel (HLang c I)} {T : Steps.DomTree} (hP : hPreWith f.skel T = true)
    (hE : ∀ v o, L.lookup v = some o → ∃ ba, AtEnterW f T L ba v o) (hC : CoveredW f T L)
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C (mapFunc L f) s o) :
    (BlockInvW f T c.structs s.1 s.2.1 s.2.2.1 ∧ AliasBlkW f T L s.1 s.2.1) → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hinv
    obtain ⟨h₁', hnext⟩ := oneBlock_map_enterW hP hE hC hinv h₁
    exact .next h₁' (ih (hnext _ rfl))
  | done h₁ =>
    intro hinv
    exact .done (oneBlock_map_enterW hP hE hC hinv h₁).1

/-- Entries all located at block entries: the same behaviour, for any calls and any validated dominator tree `T`. -/
theorem enterSimW {T : Steps.DomTree} (hP : hPreWith f.skel T = true)
    (hE : ∀ v o, L.lookup v = some o → ∃ ba, AtEnterW f T L ba v o) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f := by
  have hC : CoveredW f T L :=
    covered_ofW hP fun v x hl _ _ _ hb hr hv => covered_entryW hP (hE v (.var x) hl).choose_spec hb hr hv x rfl
  intro C C' hCC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) (mapFunc L f) C C' hCC ρ args' args st' st
    o' ha hs h
  have he' : (f.blocks.map (mapBlock L)).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = mapBlock L b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  have hp' : H.bindVals c.structs {} f.params args = some env := hp
  exact ⟨og, ⟨b, env, hb, hp, execBlocks_map_enterW hP hE hC hr
    ⟨entry_invW hP hb hp', (fun p hp => by cases hp)⟩⟩, hog⟩

/-- Witness-parameterized `BodyClientV`: uses an arbitrary validated dominator tree `T`. -/
structure BodyClientVW (f : HFunc) (T : Steps.DomTree) (L : List (Nat × Operand)) (c : H.Ctx) (I : ExecutionEnv)
    (S : SimInv c I) where
  P : Nat → Nat → HEnv → H.State → Prop
  stepOk : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val},
    f.block? b = some blk → (T.reach.find? b).isSome = true → blk.body[k]? = some s → AliasPointW f T L b k e →
    S.V e st → P b k e st → HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e₁ →
    S.V e₁ st' → S.adv st st' → P b (k + 1) e₁ st'
  stepCall : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {g : String}
    {as : List Operand} {vals : List H.Val}, f.block? b = some blk → (T.reach.find? b).isSome = true →
    blk.body[k]? = some s → AliasPointW f T L b k e → S.V e st → P b k e st → s.inst = .base (.call g as) →
    H.bindVals c.structs e s.dsts vals = some e₁ → S.V e₁ st' → S.adv st st' →
    (∃ vs, as.mapM (H.evalOp e) = some vs ∧ S.CallF vs st vals st') → P b (k + 1) e₁ st'
  hidStep : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val},
    f.block? b = some blk → (T.reach.find? b).isSome = true → blk.body[k]? = some s → AliasPointW f T L b k e →
    S.V e st → P b k e st → HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e₁ →
    CompletesW f T L b k s e₁
  hidCall : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st : H.State} {g : String} {as : List Operand}
    {vals : List H.Val}, f.block? b = some blk → (T.reach.find? b).isSome = true → blk.body[k]? = some s →
    AliasPointW f T L b k e → S.V e st → P b k e st → s.inst = .base (.call g as) →
    H.bindVals c.structs e s.dsts vals = some e₁ → CompletesW f T L b k s e₁

/-- Witness-parameterized `ClientV`: uses an arbitrary validated dominator tree `T`. -/
structure ClientVW (f : HFunc) (T : Steps.DomTree) (L : List (Nat × Operand)) (c : H.Ctx) (I : ExecutionEnv)
    (S : SimInv c I) extends BodyClientVW f T L c I S where
  Pb : HEnv → H.State → Option Nat → Nat → Prop
  zero : ∀ {env env₁ : HEnv} {st : H.State} {prev : Option Nat} {b : Nat} {blk : HBlock}, f.block? b = some blk →
    BlockInvW f T c.structs env prev b → AliasBlkW f T L env prev → S.V env st → Pb env st prev b →
    H.enter c.structs env prev blk = some env₁ → P b 0 env₁ st
  edge : ∀ {b : Nat} {blk : HBlock} {e : HEnv} {st : H.State} {dest : Nat}, f.block? b = some blk →
    (T.reach.find? b).isSome = true → AliasPointW f T L b blk.body.length e → S.V e st → P b blk.body.length e st →
    H.stepTerm I e st blk.term = .goto dest → Pb e st (some b) dest
  init : ∀ {blk : HBlock} {args : List H.Val} {env : HEnv} {st : H.State}, f.blocks.head? = some blk →
    H.bindVals c.structs {} f.params args = some env → S.V env st → Pb env st none blk.id

/-- Witness-parameterized state-free `BodyClient`: uses an arbitrary validated dominator tree `T`. -/
structure BodyClientW (f : HFunc) (T : Steps.DomTree) (L : List (Nat × Operand)) (c : H.Ctx) (I : ExecutionEnv) where
  P : Nat → Nat → HEnv → Prop
  stepOk : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val},
    f.block? b = some blk → (T.reach.find? b).isSome = true → blk.body[k]? = some s → AliasPointW f T L b k e →
    P b k e → HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e₁ → P b (k + 1) e₁
  stepCall : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {g : String} {as : List Operand}
    {vals : List H.Val}, f.block? b = some blk → (T.reach.find? b).isSome = true → blk.body[k]? = some s →
    AliasPointW f T L b k e → P b k e → s.inst = .base (.call g as) → H.bindVals c.structs e s.dsts vals = some e₁ →
    P b (k + 1) e₁
  hidStep : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val},
    f.block? b = some blk → (T.reach.find? b).isSome = true → blk.body[k]? = some s → AliasPointW f T L b k e →
    P b k e → HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e₁ → CompletesW f T L b k s e₁
  hidCall : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {g : String} {as : List Operand}
    {vals : List H.Val}, f.block? b = some blk → (T.reach.find? b).isSome = true → blk.body[k]? = some s →
    AliasPointW f T L b k e → P b k e → s.inst = .base (.call g as) → H.bindVals c.structs e s.dsts vals = some e₁ →
    CompletesW f T L b k s e₁

/-- Witness-parameterized state-free `Client`: uses an arbitrary validated dominator tree `T`. -/
structure ClientW (f : HFunc) (T : Steps.DomTree) (L : List (Nat × Operand)) (c : H.Ctx) (I : ExecutionEnv)
    extends BodyClientW f T L c I where
  Pb : HEnv → Option Nat → Nat → Prop
  zero : ∀ {env env₁ : HEnv} {prev : Option Nat} {b : Nat} {blk : HBlock}, f.block? b = some blk →
    BlockInvW f T c.structs env prev b → AliasBlkW f T L env prev → Pb env prev b →
    H.enter c.structs env prev blk = some env₁ → P b 0 env₁
  edge : ∀ {b : Nat} {blk : HBlock} {e : HEnv} {st : H.State} {dest : Nat}, f.block? b = some blk →
    (T.reach.find? b).isSome = true → AliasPointW f T L b blk.body.length e → P b blk.body.length e →
    H.stepTerm I e st blk.term = .goto dest → Pb e (some b) dest
  init : ∀ {blk : HBlock} {args : List H.Val} {env : HEnv}, f.blocks.head? = some blk →
    H.bindVals c.structs {} f.params args = some env → Pb env none blk.id

/-- Lift a state-free `BodyClientW` to any `SimInv`. -/
def BodyClientW.toVAt {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {T : Steps.DomTree} {L : List (Nat × Operand)}
    (S : SimInv c I) (K : BodyClientW f T L c I) : BodyClientVW f T L c I S where
  P b k e _ := K.P b k e
  stepOk hb hr hs hα _ hK h hbv _ _ := K.stepOk hb hr hs hα hK h hbv
  stepCall hb hr hs hα _ hK hi hbv _ _ _ := K.stepCall hb hr hs hα hK hi hbv
  hidStep hb hr hs hα _ hK h hbv := K.hidStep hb hr hs hα hK h hbv
  hidCall hb hr hs hα _ hK hi hbv := K.hidCall hb hr hs hα hK hi hbv

/-- Lift a state-free `ClientW` to any `SimInv`. -/
def ClientW.toVAt {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {T : Steps.DomTree} {L : List (Nat × Operand)}
    (S : SimInv c I) (K : ClientW f T L c I) : ClientVW f T L c I S where
  toBodyClientVW := K.toBodyClientW.toVAt S
  Pb e _ := K.Pb e
  zero hb hi ha _ hpb he := K.zero hb hi ha hpb he
  edge hb hr hα _ hK ht := K.edge hb hr hα hK ht
  init hb hp _ := K.init hb hp

/-- Witness-parameterized `body_mapV`. -/
theorem body_mapVW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {T : Steps.DomTree} {L : List (Nat × Operand)}
    {S : SimInv c I} {C : CallRel (HLang c I)} (hP : hPreWith f.skel T = true) (hC : CoveredW f T L)
    (K : BodyClientVW f T L c I S) (hCk : S.CallOk C) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (T.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State}
      {o : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → AliasPointW f T L b k e → S.V e st → K.P b k e st →
      ExecBodyO (HLang c I) C e (l.map (HStmt.mapOps (aliasOp L))) st o →
      ExecBodyO (HLang c I) C e l st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ →
        AliasPointW f T L b (k + l.length) e₂ ∧ S.V e₂ st₂ ∧ K.P b (k + l.length) e₂ st₂
  | [], k, post, e, st, o, hd, hα, hV, hK, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.nil, fun e₂ st₂ h' => by
      obtain ⟨rfl, rfl⟩ := BOut.cont.inj h'
      simpa using ⟨hα, hV, hK⟩⟩
  | s :: rest, k, post, e, st, o, hd, hα, hV, hK, h => by
    simp only [List.map_cons] at h
    have hsk : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have hag := stmt_agreeW hP hC hb hr hsk hα
    have hlen : k + 1 + rest.length = k + (s :: rest).length := by simp; omega
    rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
        ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
    · have hs' : HStep c I e st s (.ok vs st₁) := hstep_mapOps hag hs
      have hbv' : H.bindVals c.structs e s.dsts vs = some e₁ := hbv
      obtain ⟨hV₁, hadv⟩ := S.step hV hs' hbv'
      have hα₁ := alias_succW hb hsk hα hbv' (K.hidStep hb hr hsk hα hV hK hs' hbv')
      obtain ⟨hr', hend⟩ :=
        body_mapVW hP hC K hCk hb hr rest hd' hα₁ hV₁ (K.stepOk hb hr hsk hα hV hK hs' hbv' hV₁ hadv) hrr
      exact ⟨.step hs' hbv' hr', fun e₂ st₂ h' => by rw [← hlen]; exact hend e₂ st₂ h'⟩
    · exact ⟨.halt (hstep_mapOps hag hs), fun _ _ h' => by cases h'⟩
    · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (aliasOp L) as₀
          (fun o ho => hag o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      have hbv' : H.bindVals c.structs e s.dsts rs = some e₁ := hbv
      obtain ⟨hV₁, hadv⟩ := S.call hCk hV ha' hc hbv'
      have hα₁ := alias_succW hb hsk hα hbv' (K.hidCall hb hr hsk hα hV hK hsi hbv')
      obtain ⟨hr', hend⟩ :=
        body_mapVW hP hC K hCk hb hr rest hd' hα₁ hV₁
          (K.stepCall hb hr hsk hα hV hK hsi hbv' hV₁ hadv ⟨vs, ha', S.callF hCk hV ha' hc⟩) hrr
      exact ⟨.call (hSyn_call.mpr hsi) ha' hc hbv' hr', fun e₂ st₂ h' => by rw [← hlen]; exact hend e₂ st₂ h'⟩
    · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (aliasOp L) as₀
          (fun o ho => hag o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      exact ⟨.callHalt (hSyn_call.mpr hsi) ha' hc, fun _ _ h' => by cases h'⟩

/-- Witness-parameterized `AInvV`. -/
def AInvVW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {T : Steps.DomTree} {L : List (Nat × Operand)}
    {S : SimInv c I} (K : ClientVW f T L c I S) (s : (HLang c I).BState) : Prop :=
  BlockInvW f T c.structs s.1 s.2.1 s.2.2.1 ∧ AliasBlkW f T L s.1 s.2.1 ∧ S.V s.1 s.2.2.2 ∧ K.Pb s.1 s.2.2.2 s.2.1 s.2.2.1

/-- Witness-parameterized `oneBlock_mapV`. -/
theorem oneBlock_mapVW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {T : Steps.DomTree} {L : List (Nat × Operand)}
    {S : SimInv c I} {C : CallRel (HLang c I)} (hP : hPreWith f.skel T = true) (hW : LocatedW f T L)
    (hC : CoveredW f T L) (K : ClientVW f T L c I S) (hCk : S.CallOk C) {s : (HLang c I).BState} {n : Next (HLang c I)}
    (hinv : AInvVW K s) (h : OneBlock (HLang c I) C (mapFunc L f) s n) :
    OneBlock (HLang c I) C f s n ∧ ∀ t, n = .next t → AInvVW K t := by
  obtain ⟨env, prev, id, st⟩ := s
  obtain ⟨hbi, hal, hV, hpb⟩ := hinv
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? (mapFunc L f) id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C env₁ b'.body st o →
      ∃ b, f.block? id = some b ∧ b' = mapBlock L b ∧ (HLang c I).enter env prev b = some env₁ ∧
        ExecBodyO (HLang c I) C env₁ b.body st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ →
          AliasPointW f T L id b.body.length e₂ ∧ S.V e₂ st₂ ∧ K.P id b.body.length e₂ st₂ := by
    intro b' env₁ o hb he hbody
    obtain ⟨b, hb₀, rfl⟩ := block_mapFunc hb
    have hb₀' : f.block? id = some b := hb₀
    have he₀ : H.enter c.structs env prev b = some env₁ := by
      rw [← enter_mapW hP hC hb₀' hbi hal, enter_eq c I]; exact he
    obtain ⟨hbody', hend⟩ := body_mapVW hP hC K.toBodyClientVW hCk hb₀' hbi.reach b.body (k := 0) (post := [])
      (by simp) (alias_zeroW hP hW hb₀' hbi hal he₀) (S.enter hV he₀) (K.zero hb₀' hbi hal hV hpb he₀) hbody
    exact ⟨b, hb₀', rfl, by rw [← enter_eq c I]; exact he₀, hbody', fun e₂ st₂ h => by
      simpa using hend e₂ st₂ h⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hα, hV₂, hK⟩ := hend _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agreeW hP hC hb₀ hbi.reach hα)] at ht'
    have hone : OneBlock (HLang c I) C f (env, prev, id, st) (.next (_, some id, _, _)) :=
      .goto hb₀ he₀ hbody₀ ht'
    obtain ⟨hgo, rfl⟩ := hTRes_goto ht'
    exact ⟨hone, fun t ht => by
      cases ht
      exact ⟨oneBlock_invW hP hbi hone, alias_edgeW hb₀ hα, hV₂, K.edge hb₀ hbi.reach hα hV₂ hK hgo⟩⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    have hα := (hend _ _ rfl).1
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agreeW hP hC hb₀ hbi.reach hα)] at ht'
    exact ⟨.ret hb₀ he₀ hbody₀ ht', fun t ht => by cases ht⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    have hα := (hend _ _ rfl).1
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agreeW hP hC hb₀ hbi.reach hα)] at ht'
    exact ⟨.halt hb₀ he₀ hbody₀ ht', fun t ht => by cases ht⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, -⟩ := core hb he hbody
    exact ⟨.bodyHalt hb₀ he₀ hbody₀, fun t ht => by cases ht⟩

/-- Witness-parameterized `execBlocks_mapV`. -/
theorem execBlocks_mapVW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {T : Steps.DomTree} {L : List (Nat × Operand)}
    {S : SimInv c I} {C : CallRel (HLang c I)} (hP : hPreWith f.skel T = true) (hW : LocatedW f T L)
    (hC : CoveredW f T L) (K : ClientVW f T L c I S) (hCk : S.CallOk C) {s : (HLang c I).BState} {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C (mapFunc L f) s o) : AInvVW K s → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hinv
    obtain ⟨h₁', hnext⟩ := oneBlock_mapVW hP hW hC K hCk hinv h₁
    exact .next h₁' (ih (hnext _ rfl))
  | done h₁ =>
    intro hinv
    exact .done (oneBlock_mapVW hP hW hC K hCk hinv h₁).1

/-- Witness-parameterized `aliasSim_genV`: aliases substituted using an explicit validated dominator tree `T`. -/
theorem aliasSim_genVW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {T : Steps.DomTree} {L : List (Nat × Operand)}
    (S : SimInv c I) (hP : hPreWith f.skel T = true) (hW : LocatedW f T L) (hC : CoveredW f T L)
    (K : ClientVW f T L c I S) : ∀ C, S.CallOk C → FuncSimAt (HLang c I) S.R C (mapFunc L f) f := by
  intro C hCk C' hCC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl S.fund (mapFunc L f) C C' hCC ρ args' args st' st
    o' ha hs h
  have he' : (f.blocks.map (mapBlock L)).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = mapBlock L b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  have hp' : H.bindVals c.structs {} f.params args = some env := hp
  have hV := S.init hs ha hp'
  exact ⟨og, ⟨b, env, hb, hp, execBlocks_mapVW hP hW hC K hCk hr
    ⟨entry_invW hP hb hp', (fun p hp => by cases hp), hV, K.init hb hp' hV⟩⟩, hog⟩

/-- Witness-parameterized `aliasSim_gen` at `Rel.eqSub` for a state-free `ClientW`. -/
theorem aliasSim_genW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {T : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel T = true) (hW : LocatedW f T L) (hC : CoveredW f T L) (K : ClientW f T L c I) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f :=
  fun C => aliasSim_genVW (SimInv.eqSub c I) hP hW hC (K.toVAt (SimInv.eqSub c I)) C trivial

end sim

end Fe.Sonatina.Stage3.Place.AliasGen
