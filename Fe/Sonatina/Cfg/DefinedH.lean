import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.H.Wf
import Fe.Sonatina.Steps.Defined
import Fe.Sonatina.Steps.Run

/-!
# Definedness and typing along a run of a handover-IR function

A pass that deletes instructions (dead slots, dead code, CFG cleanup) is proved by simulation:
the output's run is matched by a run of the input, which still executes what the output lost.  The
proof must show the input is not stuck there: the operands of the deleted statement are bound, to
values of the type their definition declares (`bindVals` is where H's `ExecBody` is stuck on
anything else, I10).  The machine IR has this layer in `Steps/Defined.lean`; this is H's.

## The check

`hPre f` (decidable, like `Cfg.mPre` for the machine IR) holds of a function `f` of H when, on its
skeleton `f.skel` (`HFunc.skel`: the same blocks, phis, results, uses and terminators):

- `Func.cfgOk`: block ids are distinct (`useOk_sound` and `Func.block?` need it), and each phi has
  an operand from each predecessor (`phi_operand`: entering `b` from `p`, `enter` finds one).  The
  rest of `cfgOk` (an entry with no phis, no edge into the entry, every target a block) the
  invariant does not use; it is in the check because `wfH` runs the same one (reason `cfg`);
- `DomTree.valid` of `domTree f.skel`: `DomTree.dominates`, `valid_edge` and `anc_of_edge` are
  about a valid tree (reason `dom`);
- `ssa`: every value is defined once (`distinct` of `defList`, so each is declared at one type,
  `decl_unique`), and every use is dominated by its definition (reasons `duplicateDef`,
  `dominance`).

These are `wfH`'s `cfg`, `dom`, `duplicateDef` and `dominance` checks, per function.  `hWhy f` is
the diagnostic: the first reason `hPre f` rejects, if any.

## The invariant

`DefinedH.PointInv f structs b k env`: every value whose definition dominates the point before statement
`k` of block `b` (`DomAt f.skel f.dom b k`; before the terminator for `k` the statement count) is
bound in `env`, to a value that fits (`Val.fitsIn structs`: an integer or a pointer as `Val.fits`
has it, an aggregate field by field against its struct or array type) every type `f` declares it at
(`HFunc.Decl`, unique under `hPre`).  `DefinedH.BlockInv f structs env prev b` is what
holds on entering `b` from `prev` (the parameters bound; `b` reachable; the edge; everything
defined in an ancestor-or-self of the predecessor bound).

The typing half comes from the same induction as the binding half, because every binding in H goes
through `bindVals`, which checks `Val.fitsIn structs` against the declared type: preservation across a
statement (`point_succ`), a phi entry (`point_zero`) and a call's results (the same `bindVals`)
needs only the `bindVals` fact.  So the invariant holds whatever `C` answers calls, and for
`alloca` and `evm_malloc` too.

## The shape of the lemmas

They are stated over the shared layer's relations at `HLang c I` (`Cfg/Sem.lean`): `ExecBodyO`,
`OneBlock`, `ExecBlocksO`, which `Sim` and the deletion pilot (`Cfg/MiniAdce.lean`) induct on, with
the calls answered by any `C : CallRel (HLang c I)`, so also by the module's own runs (the generic
`ExecFunc`, which `execFunc_gen` ties to H's `H.ExecFunc`).  They are over H directly rather than over `Lang`: the laws a
generic statement would need (a skeleton, a typing predicate on values, "a terminator's target is
a successor", "a phi's operand is the one `inc` finds") are all H's, and the machine IR has its own
proof.

In the order a deletion proof calls them:
`entry_inv` (the function's entry, from `bindVals {} f.params args`), `oneBlock_inv` (a block of the
input goes to a block state that satisfies `BlockInv`), `point_zero` (entering: the point before
the first statement), `point_succ` (across one statement), `prefix_inv` / `body_inv` /
`execBody_inv` (along the block's statements),
`stmt_uses`, `term_uses`, `phi_operand` (at a point, the operands the point uses evaluate),
`blockInv_of_point` (from the end of a block to a successor's entry).  `defined` packages them for
a whole run.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.Steps

/-! ## The function as machine IR's syntax -/

namespace DefinedH

variable {structs : List (String × List Ty)}

theorem skel_blocks (f : H.HFunc) : f.skel.blocks = f.blocks.map H.HBlock.skel := rfl

theorem skel_block? (f : H.HFunc) (b : Nat) :
    f.skel.block? b = (f.block? b).map H.HBlock.skel := by
  simp only [Func.block?, H.HFunc.block?, skel_blocks, List.find?_map]
  rfl

theorem skel_succs (t : H.HTerm) : t.skel.succs = t.succs := by
  cases t <;> rfl

theorem skel_head (f : H.HFunc) {e : H.HBlock} (he : f.blocks.head? = some e) :
    f.skel.blocks.head? = some e.skel := by
  rw [skel_blocks, List.head?_map, he]; rfl

/-- An edge of the skeleton is a successor of a block of `f`. -/
theorem edge_skel {f : H.HFunc} {p b : Nat} :
    Edge f.skel p b ↔ ∃ blk, f.block? p = some blk ∧ b ∈ blk.term.succs := by
  unfold Edge
  simp only [skel_block?, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, ⟨blk, hb, rfl⟩, h⟩
    exact ⟨blk, hb, by simpa [H.HBlock.skel, skel_succs] using h⟩
  · rintro ⟨blk, hb, h⟩
    exact ⟨_, ⟨blk, hb, rfl⟩, by simpa [H.HBlock.skel, skel_succs] using h⟩

/-! ## Declared types -/

/-- A type found by a lookup in the table is declared. -/
theorem decl_of_lookup {f : H.HFunc} {v : Nat} {ty : Ty} (h : f.decls.lookup v = some ty) :
    f.Decl v ty := mem_of_lookup h

theorem decl_param {f : H.HFunc} {p : Nat × Ty} (hp : p ∈ f.params) : f.Decl p.1 p.2 := by
  simp only [H.HFunc.Decl, H.HFunc.decls, H.Parse.declTypes, List.mem_append]
  exact Or.inl hp

theorem decl_phi {f : H.HFunc} {blk : H.HBlock} (hb : blk ∈ f.blocks) {φ : Phi}
    (hφ : φ ∈ blk.phis) : f.Decl φ.dst φ.ty := by
  simp only [H.HFunc.Decl, H.HFunc.decls, H.Parse.declTypes, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨blk, hb, Or.inl ⟨φ, hφ, rfl⟩⟩

theorem decl_dst {f : H.HFunc} {blk : H.HBlock} (hb : blk ∈ f.blocks) {s : H.HStmt}
    (hs : s ∈ blk.body) {d : Nat × Ty} (hd : d ∈ s.dsts) : f.Decl d.1 d.2 := by
  simp only [H.HFunc.Decl, H.HFunc.decls, H.Parse.declTypes, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨blk, hb, Or.inr ⟨s, hs, hd⟩⟩

theorem zipIdx_flatMap_fst {α : Type} (g : α → List (Nat × Ty)) (D : Nat → Def) :
    ∀ (l : List α) (n : Nat),
      ((l.zipIdx n).flatMap fun sk => (g sk.1).map fun d => (d.1, D sk.2)).map (·.1) =
        (l.flatMap g).map (·.1)
  | [], _ => rfl
  | a :: l, n => by
    simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.map_map,
      zipIdx_flatMap_fst g D l (n + 1)]
    rfl

theorem defBlock_keys (b : H.HBlock) :
    ((b.skel.phis.map fun phi => (phi.dst, Def.phi b.skel.id)) ++
      b.skel.body.zipIdx.flatMap fun sk => sk.1.dsts.map fun d => (d.1, Def.stmt b.skel.id sk.2)).map
        (·.1) =
      ((b.phis.map fun p => (p.dst, p.ty)) ++ b.body.flatMap (·.dsts)).map (·.1) := by
  rw [List.map_append, List.map_append,
    zipIdx_flatMap_fst (fun s : Stmt => s.dsts) (Def.stmt b.skel.id) b.skel.body 0]
  simp [H.HBlock.skel, List.flatMap_map, Function.comp_def]

/-- The declarations and the definitions of the skeleton name the same values, in the same order. -/
theorem declTypes_keys (f : H.HFunc) :
    (H.Parse.declTypes f.params f.blocks).map (·.1) = (defList f.skel).map (·.1) := by
  unfold H.Parse.declTypes defList
  rw [List.map_append, List.map_append]
  congr 1
  · simp [List.map_map, Function.comp_def]; rfl
  · rw [skel_blocks, List.flatMap_map, List.map_flatMap, List.map_flatMap]
    exact List.flatMap_congr fun b _ => (defBlock_keys b).symm

/-- A value is declared at one type (for any dominator tree `T` accepting SSA). -/
theorem decl_uniqueW {f : H.HFunc} {T : DomTree} (h : ssa f.skel T = true) {v : Nat} {t₁ t₂ : Ty}
    (h₁ : f.Decl v t₁) (h₂ : f.Decl v t₂) : t₁ = t₂ :=
  nodup_fst_fun (by unfold H.HFunc.decls; rw [declTypes_keys]; exact UniqueDefs.of_ssa h) h₁ h₂

/-- A value is declared at one type. -/
theorem decl_unique {f : H.HFunc} (h : ssa f.skel (domTree f.skel) = true) {v : Nat} {t₁ t₂ : Ty}
    (h₁ : f.Decl v t₁) (h₂ : f.Decl v t₂) : t₁ = t₂ :=
  decl_uniqueW h h₁ h₂

/-- Every value is declared at one type, as `decl_unique` says. -/
def DeclUnique (f : H.HFunc) : Prop := ∀ v t₁ t₂, f.Decl v t₁ → f.Decl v t₂ → t₁ = t₂

theorem hPreWith_declUnique {f : H.HFunc} {T : DomTree} (h : hPreWith f.skel T = true) : DeclUnique f :=
  fun _ _ _ h₁ h₂ => decl_uniqueW (hPreWith_ssa h) h₁ h₂

theorem hPre_declUnique {f : H.HFunc} (h : hPre f = true) : DeclUnique f :=
  hPreWith_declUnique h

theorem hPreWith_ids {f : H.HFunc} {T : DomTree} (h : hPreWith f.skel T = true) : (f.skel.blocks.map (·.id)).Nodup := by
  have hc := hPreWith_cfgOk h
  unfold Func.cfgOk at hc
  split at hc
  · cases hc
  · simp only [Bool.and_eq_true] at hc
    exact distinct_nodup hc.1.2

theorem hPre_ids {f : H.HFunc} (h : hPre f = true) : (f.skel.blocks.map (·.id)).Nodup :=
  hPreWith_ids h

/-! ## Bindings -/

theorem foldl_bind_other {β : Type} {g : H.HEnv → β → H.HEnv} (key : β → Nat) (val : β → H.Val)
    (hg : ∀ m x, g m x = m.insert (key x) (val x)) :
    ∀ (l : List β) (e : H.HEnv) (k : Nat), k ∉ l.map key → (l.foldl g e)[k]? = e[k]?
  | [], _, _, _ => rfl
  | x :: l, e, k, hk => by
    have hx : key x ≠ k := fun h => hk (by rw [← h]; exact List.mem_cons_self ..)
    rw [List.foldl_cons, foldl_bind_other key val hg l _ k
      (fun h => hk (List.mem_cons_of_mem _ h)), hg, insert_get]
    simp [hx]

theorem foldl_bind_last {β : Type} {g : H.HEnv → β → H.HEnv} (key : β → Nat) (val : β → H.Val)
    (hg : ∀ m x, g m x = m.insert (key x) (val x)) :
    ∀ (l : List β) (e : H.HEnv) (k : Nat), k ∈ l.map key →
      ∃ y ∈ l, key y = k ∧ (l.foldl g e)[k]? = some (val y)
  | [], _, _, h => by cases h
  | x :: l, e, k, h => by
    by_cases hk : k ∈ l.map key
    · obtain ⟨y, hy, hyk, hr⟩ := foldl_bind_last key val hg l (g e x) k hk
      exact ⟨y, List.mem_cons_of_mem _ hy, hyk, by rw [List.foldl_cons]; exact hr⟩
    · have hkx : key x = k := by
        rcases List.mem_cons.mp (List.map_cons .. ▸ h) with h | h
        · exact h.symm
        · exact absurd h hk
      exact ⟨x, List.mem_cons_self .., hkx, by
        rw [List.foldl_cons, foldl_bind_other key val hg l _ k hk, hg, insert_get]
        simp [hkx]⟩

/-- What binding does: the keys it does not name keep their values, and each key it names has a
    value that fits the type of one of its entries for the key. -/
theorem bindVals_get {env env' : H.HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs env ds vs = some env') :
    (∀ k, k ∉ ds.map (·.1) → env'[k]? = env[k]?) ∧
      ∀ d ∈ ds, ∃ val d', d' ∈ ds ∧ d'.1 = d.1 ∧ env'[d.1]? = some val ∧
        val.fitsIn structs d'.2 = true := by
  unfold H.bindVals at h
  split at h
  · next hc =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨hlen, hfit⟩ := hc
    refine ⟨fun k hk => foldl_bind_other (fun x => x.1.1) (fun x => x.2)
      (fun m x => by rcases x with ⟨⟨_, _⟩, _⟩; rfl) _ env k fun hm => hk ?_, fun d hd => ?_⟩
    · obtain ⟨⟨d, v⟩, hx, rfl⟩ := List.mem_map.mp hm
      exact List.mem_map_of_mem (List.of_mem_zip hx).1
    · have hd' := hd
      rw [← List.map_fst_zip (by omega : ds.length ≤ vs.length)] at hd'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd'
      obtain ⟨y, hy, hyk, hr⟩ := foldl_bind_last
        (g := fun (m : H.HEnv) (x : (Nat × Ty) × H.Val) => m.insert x.1.1 x.2)
        (fun x => x.1.1) (fun x => x.2) (fun m x => rfl) (ds.zip vs) env x.1.1
        (List.mem_map_of_mem hx)
      exact ⟨y.2, y.1, (List.of_mem_zip hy).1, hyk, hr, hfit y hy⟩
  · cases h

/-! ## The invariant -/

/-- `env` binds `v`, to a value that fits every type `f` declares `v` at, in the module whose
    struct types are `structs` (`Val.fitsIn`: an aggregate fits its struct or array type). -/
def Bound (f : H.HFunc) (structs : List (String × List Ty)) (env : H.HEnv) (v : Nat) : Prop :=
  ∃ val, env[v]? = some val ∧ ∀ ty, f.Decl v ty → val.fitsIn structs ty = true

/-- What holds at the point before statement `k` of block `b`, over a given dominator tree `T`. -/
def PointInvW (f : H.HFunc) (T : DomTree) (structs : List (String × List Ty)) (b k : Nat) (env : H.HEnv) :
    Prop :=
  ∀ v, DomAt f.skel T b k v → Bound f structs env v

/-- What holds at the point before statement `k` of block `b` (before its terminator for `k` the
    statement count): every value whose definition dominates the point is bound, to a value that
    fits its declared type. -/
abbrev PointInv (f : H.HFunc) (structs : List (String × List Ty)) (b k : Nat) (env : H.HEnv) :
    Prop :=
  PointInvW f f.dom structs b k env

/-- What holds when block `b` is entered from `prev` in `env`, over a given dominator tree `T`. -/
def BlockInvW (f : H.HFunc) (T : DomTree) (structs : List (String × List Ty)) (env : H.HEnv)
    (prev : Option Nat) (b : Nat) : Prop :=
  (∀ p ∈ f.params, Bound f structs env p.1) ∧ (T.reach.find? b).isSome = true ∧
  match prev with
  | none => T.idom.find? b = none
  | some p => (T.reach.find? p).isSome = true ∧ Edge f.skel p b ∧
      ∀ d v, T.Anc d p → DefinedIn f.skel d v → Bound f structs env v

/-- What holds when block `b` is entered from `prev` in `env`: the parameters are bound; the
    block is reachable; entered from nowhere it has no immediate dominator; entered from `p`, `p`
    is reachable, `p → b` is an edge, and every value defined in an ancestor-or-self of `p` is
    bound. -/
abbrev BlockInv (f : H.HFunc) (structs : List (String × List Ty)) (env : H.HEnv)
    (prev : Option Nat) (b : Nat) : Prop :=
  BlockInvW f f.dom structs env prev b

theorem BlockInvW.reach {f : H.HFunc} {T : DomTree} {env : H.HEnv} {prev : Option Nat} {b : Nat}
    (h : BlockInvW f T structs env prev b) : (T.reach.find? b).isSome = true := h.2.1

theorem BlockInv.reach {f : H.HFunc} {env : H.HEnv} {prev : Option Nat} {b : Nat}
    (h : BlockInv f structs env prev b) : (f.dom.reach.find? b).isSome = true := h.2.1

theorem bound_bind {f : H.HFunc} (hU : DeclUnique f) {env env' : H.HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} (h : H.bindVals structs env ds vs = some env') (hds : ∀ d ∈ ds, f.Decl d.1 d.2)
    {v : Nat} (hv : v ∈ ds.map (·.1) ∨ Bound f structs env v) : Bound f structs env' v := by
  obtain ⟨hframe, hnew⟩ := bindVals_get h
  by_cases hm : v ∈ ds.map (·.1)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    obtain ⟨val, d', hd', hk, hget, hfit⟩ := hnew d hd
    refine ⟨val, hget, fun ty hty => ?_⟩
    have := hU d.1 ty d'.2 hty (by rw [← hk]; exact hds d' hd')
    rw [this]; exact hfit
  · rcases hv with hv | ⟨val, hval, hfit⟩
    · exact absurd hv hm
    · exact ⟨val, by rw [hframe v hm]; exact hval, hfit⟩

theorem entry_invW {f : H.HFunc} {T : DomTree} (hP : hPreWith f.skel T = true) {e : H.HBlock}
    (he : f.blocks.head? = some e) {args : List H.Val} {env : H.HEnv}
    (hp : H.bindVals structs {} f.params args = some env) :
    BlockInvW f T structs env none e.id := by
  obtain ⟨hre, hroot⟩ := DomTree.valid_entry (hPreWith_valid hP) (skel_head f he)
  exact ⟨fun p hp' => bound_bind (hPreWith_declUnique hP) hp (fun d hd => decl_param hd)
    (Or.inl (List.mem_map_of_mem hp')), hre, hroot⟩

/-- The function's entry: the parameters bound by the call. -/
theorem entry_inv {f : H.HFunc} (hP : hPre f = true) {e : H.HBlock} (he : f.blocks.head? = some e)
    {args : List H.Val} {env : H.HEnv} (hp : H.bindVals structs {} f.params args = some env) :
    BlockInv f structs env none e.id :=
  entry_invW hP he hp

theorem point_zeroW {c : H.Ctx} {I : ExecutionEnv} {f : H.HFunc} {T : DomTree} (hP : hPreWith f.skel T = true)
    {env : H.HEnv} {prev : Option Nat} {b : Nat} (hi : BlockInvW f T c.structs env prev b) {blk : H.HBlock}
    (hb : f.block? b = some blk) {env₁ : H.HEnv} (he : (HLang c I).enter env prev blk = some env₁) :
    PointInvW f T c.structs b 0 env₁ := by
  rw [← enter_eq] at he
  obtain ⟨vals, hbind⟩ : ∃ vals, H.bindVals c.structs env (blk.phis.map fun phi => (phi.dst, phi.ty)) vals =
      some env₁ := by
    unfold H.enter at he
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨vals, -, hbind⟩ := he
    exact ⟨vals, hbind⟩
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hU := hPreWith_declUnique hP
  have hds : ∀ d ∈ blk.phis.map (fun phi => (phi.dst, phi.ty)), f.Decl d.1 d.2 := by
    intro d hd
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact decl_phi hmem hφ
  intro v hv
  obtain ⟨hpar, _, hprev⟩ := hi
  rcases hv with hp | ⟨blk', hb', hphi | ⟨j, hj, _⟩⟩ | ⟨d, hne, ha, hdef⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    exact bound_bind hU hbind hds (Or.inr (hpar p hp'))
  · rw [hbs] at hb'; cases hb'
    refine bound_bind hU hbind hds (Or.inl ?_)
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hphi
    exact List.mem_map.mpr ⟨(φ.dst, φ.ty), List.mem_map_of_mem hφ, rfl⟩
  · exact absurd hj (Nat.not_lt_zero _)
  · refine bound_bind hU hbind hds (Or.inr ?_)
    cases prev with
    | none =>
      rcases ha.inv with h | ⟨i, hi, _⟩
      · exact absurd h hne
      · simp only at hprev; rw [hprev] at hi; cases hi
    | some p =>
      obtain ⟨hpr, hedge, hdefs⟩ := hprev
      rcases DomTree.anc_of_edge (hPreWith_valid hP) hpr hedge ha with h | ha'
      · exact absurd h hne
      · exact hdefs d v ha' hdef

/-- Entering a block: the point before its first statement. -/
theorem point_zero {c : H.Ctx} {I : ExecutionEnv} {f : H.HFunc} (hP : hPre f = true)
    {env : H.HEnv} {prev : Option Nat} {b : Nat} (hi : BlockInv f c.structs env prev b) {blk : H.HBlock}
    (hb : f.block? b = some blk) {env₁ : H.HEnv} (he : (HLang c I).enter env prev blk = some env₁) :
    PointInv f c.structs b 0 env₁ :=
  point_zeroW hP hi hb he

theorem point_succW {f : H.HFunc} {T : DomTree} (hP : hPreWith f.skel T = true) {b k : Nat} {blk : H.HBlock}
    (hb : f.block? b = some blk) {s : H.HStmt} (hs : blk.body[k]? = some s) {env : H.HEnv}
    (hpi : PointInvW f T structs b k env) {vs : List H.Val} {env' : H.HEnv}
    (h : H.bindVals structs env s.dsts vs = some env') : PointInvW f T structs b (k + 1) env' := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hU := hPreWith_declUnique hP
  have hds : ∀ d ∈ s.dsts, f.Decl d.1 d.2 := fun d hd =>
    decl_dst hmem (List.mem_of_getElem? hs) hd
  intro v hv
  rcases hv with hp | ⟨blk', hb', hphi | ⟨j, hj, s', hs', hv'⟩⟩ | hanc
  · exact bound_bind hU h hds (Or.inr (hpi v (Or.inl hp)))
  · exact bound_bind hU h hds (Or.inr (hpi v (Or.inr (Or.inl ⟨blk', hb', Or.inl hphi⟩))))
  · by_cases hjk : j < k
    · exact bound_bind hU h hds
        (Or.inr (hpi v (Or.inr (Or.inl ⟨blk', hb', Or.inr ⟨j, hjk, s', hs', hv'⟩⟩))))
    · have hjk' : j = k := by omega
      subst hjk'
      rw [hbs] at hb'; cases hb'
      simp only [H.HBlock.skel, List.getElem?_map, hs, Option.map_some, Option.some.injEq] at hs'
      subst hs'
      exact bound_bind hU h hds (Or.inl hv')
  · exact bound_bind hU h hds (Or.inr (hpi v (Or.inr (Or.inr hanc))))

/-- A statement of the block: from the point before it to the point after it.  Whatever the
    statement is (an instruction, an allocation, a call), its results are bound by `bindVals`. -/
theorem point_succ {f : H.HFunc} (hP : hPre f = true) {b k : Nat} {blk : H.HBlock}
    (hb : f.block? b = some blk) {s : H.HStmt} (hs : blk.body[k]? = some s) {env : H.HEnv}
    (hpi : PointInv f structs b k env) {vs : List H.Val} {env' : H.HEnv}
    (h : H.bindVals structs env s.dsts vs = some env') : PointInv f structs b (k + 1) env' :=
  point_succW hP hb hs hpi h

theorem execBody_invW {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc} {T : DomTree}
    (hP : hPreWith f.skel T = true) {b : Nat} {blk : H.HBlock} (hb : f.block? b = some blk)
    {l : List H.HStmt} {env env' : (HLang c I).Env} {st st' : (HLang c I).St}
    (h : ExecBodyO (HLang c I) C env l st (.cont env' st')) :
    ∀ {k : Nat} {post : List H.HStmt}, blk.body.drop k = l ++ post → PointInvW f T c.structs b k env →
      PointInvW f T c.structs b (k + l.length) env' := by
  generalize hbo : BOut.cont env' st' = bo at h
  induction h with
  | nil => intro k post _ hpi; cases hbo; exact hpi
  | @step env₀ env₁ s rest st₀ st₁ vs o hs hbv hr ih =>
    intro k post hd hpi
    have hs' : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have := ih hbo hd' (point_succW hP hb hs' hpi hbv)
    rwa [show k + 1 + rest.length = k + (s :: rest).length by simp; omega] at this
  | halt => cases hbo
  | @call env₀ env₁ s rest st₀ st₁ g as vs rs o hs ha hc hbv hr ih =>
    intro k post hd hpi
    have hs' : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have := ih hbo hd' (point_succW hP hb hs' hpi hbv)
    rwa [show k + 1 + rest.length = k + (s :: rest).length by simp; omega] at this
  | callHalt => cases hbo

/-- A run of statements of the block, from the point before the statement at `k`: the point
    after them.  Calls bind their results with `bindVals` too, so the calls may be answered by
    any `C`. -/
theorem execBody_inv {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc}
    (hP : hPre f = true) {b : Nat} {blk : H.HBlock} (hb : f.block? b = some blk)
    {l : List H.HStmt} {env env' : (HLang c I).Env} {st st' : (HLang c I).St}
    (h : ExecBodyO (HLang c I) C env l st (.cont env' st')) :
    ∀ {k : Nat} {post : List H.HStmt}, blk.body.drop k = l ++ post → PointInv f c.structs b k env →
      PointInv f c.structs b (k + l.length) env' :=
  execBody_invW hP hb h

theorem prefix_invW {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc} {T : DomTree}
    (hP : hPreWith f.skel T = true) {b : Nat} {blk : H.HBlock} (hb : f.block? b = some blk)
    {l post : List H.HStmt} (hbody : blk.body = l ++ post) {env₁ env₂ : (HLang c I).Env}
    {st st₂ : (HLang c I).St} (h : ExecBodyO (HLang c I) C env₁ l st (.cont env₂ st₂))
    (h₀ : PointInvW f T c.structs b 0 env₁) : PointInvW f T c.structs b l.length env₂ := by
  have := execBody_invW hP hb h (k := 0) (post := post) (by rw [hbody, List.drop_zero]) h₀
  rwa [Nat.zero_add] at this

/-- The first statements of the block, run from the point before the first: the point after
    them.  `execBody_inv` at `k = 0`. -/
theorem prefix_inv {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc}
    (hP : hPre f = true) {b : Nat} {blk : H.HBlock} (hb : f.block? b = some blk)
    {l post : List H.HStmt} (hbody : blk.body = l ++ post) {env₁ env₂ : (HLang c I).Env}
    {st st₂ : (HLang c I).St} (h : ExecBodyO (HLang c I) C env₁ l st (.cont env₂ st₂))
    (h₀ : PointInv f c.structs b 0 env₁) : PointInv f c.structs b l.length env₂ :=
  prefix_invW hP hb hbody h h₀

/-! ## The end of a block -/

theorem mapM_snd_mem {env : H.HEnv} {w : H.Val → Nat} :
    ∀ {cs : List (Operand × Nat)} {vals : List (Nat × Nat)},
      cs.mapM (H.caseEval w env) = some vals → ∀ p ∈ vals, p.2 ∈ cs.map (·.2)
  | [], vals, h, p, hp => by simp at h; subst h; cases hp
  | x :: cs, vals, h, p, hp => by
    rw [List.mapM_cons] at h
    rcases hx : H.caseEval w env x with _ | q
    · rw [hx] at h; simp at h
    rcases hr : cs.mapM (H.caseEval w env) with _ | rest
    · rw [hx, hr] at h; simp at h
    rw [hx, hr] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    have hq2 : q.2 = x.2 := by
      rcases x with ⟨o, b⟩
      simp only [H.caseEval, Option.map_eq_some_iff] at hx
      obtain ⟨a, _, rfl⟩ := hx
      rfl
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hq2]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mapM_snd_mem hr p hp)

theorem orElse_eq_some' {α : Type} {x y : Option α} {a : α} (h : (x <|> y) = some a) :
    x = some a ∨ (x = none ∧ y = some a) := by
  cases x <;> simp_all

/-- H goes only to a successor of its terminator. -/
theorem stepTerm_goto {I : ExecutionEnv} {env : H.HEnv} {st : H.State} {t : H.HTerm} {d : Nat}
    (h : H.stepTerm I env st t = .goto d) : d ∈ t.succs := by
  cases t with
  | returnCode o l =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h
  | revertWord s w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h
  | returnWord w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h
  | revertBareWord w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h
  | base t =>
    cases t <;> simp only [H.stepTerm] at h
    all_goals (repeat' split at h)
    all_goals (try simp only [H.TRes.goto.injEq, reduceCtorEq] at h)
    all_goals (try subst h)
    all_goals (try simp [H.HTerm.succs, Term.succs]; done)
    rename_i hm
    rcases orElse_eq_some' hm with h1 | ⟨-, h1⟩
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h1
      simp only [H.HTerm.succs, Term.succs]
      exact List.mem_append_right _ (mapM_snd_mem ‹_› p (List.mem_of_find?_eq_some hp))
    · simp [H.HTerm.succs, Term.succs, h1]

theorem blockInv_of_pointW {f : H.HFunc} {T : DomTree} (hP : hPreWith f.skel T = true) {env : H.HEnv} {b : Nat}
    {blk : H.HBlock} (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true)
    (hpi : PointInvW f T structs b blk.body.length env) {d : Nat} (hd : d ∈ blk.term.succs) :
    BlockInvW f T structs env (some b) d := by
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hedge : Edge f.skel b d := edge_skel.mpr ⟨blk, hb, hd⟩
  refine ⟨fun p hp => hpi p.1 (Or.inl (List.mem_map_of_mem hp)),
    (DomTree.valid_edge (hPreWith_valid hP) hr hedge).1, hr, hedge, fun d' v ha hdef => ?_⟩
  by_cases hdb : d' = b
  · subst hdb
    obtain ⟨blk', hb', hdef'⟩ := hdef
    rw [hbs] at hb'; cases hb'
    rcases hdef' with hphi | ⟨s, hs, hvs⟩
    · exact hpi v (Or.inr (Or.inl ⟨blk.skel, hbs, Or.inl hphi⟩))
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hs
      obtain ⟨hjl, _⟩ := List.getElem?_eq_some_iff.mp hj
      have hjl' : j < blk.body.length := by simpa [H.HBlock.skel] using hjl
      exact hpi v (Or.inr (Or.inl ⟨blk.skel, hbs, Or.inr ⟨j, hjl', s, hj, hvs⟩⟩))
  · exact hpi v (Or.inr (Or.inr ⟨d', hdb, ha, hdef⟩))

/-- From the point at the end of a reachable block, the entry condition of its successors. -/
theorem blockInv_of_point {f : H.HFunc} (hP : hPre f = true) {env : H.HEnv} {b : Nat}
    {blk : H.HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hpi : PointInv f structs b blk.body.length env) {d : Nat} (hd : d ∈ blk.term.succs) :
    BlockInv f structs env (some b) d :=
  blockInv_of_pointW hP hb hr hpi hd

theorem oneBlock_invW {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc} {T : DomTree}
    (hP : hPreWith f.skel T = true) {s t : (HLang c I).BState} (hi : BlockInvW f T c.structs s.1 s.2.1 s.2.2.1)
    (h : OneBlock (HLang c I) C f s (.next t)) : BlockInvW f T c.structs t.1 t.2.1 t.2.2.1 := by
  cases h with
  | goto hb he hbody ht =>
    exact blockInv_of_pointW hP hb hi.reach
      (prefix_invW hP hb (post := []) (List.append_nil _).symm hbody (point_zeroW hP hi hb he))
      (stepTerm_goto (hTRes_goto ht).1)

/-- One block of a run, from a block state satisfying `BlockInv`, to the next block state, which
    satisfies it.  The calls may be answered by any `C`. -/
theorem oneBlock_inv {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc}
    (hP : hPre f = true) {s t : (HLang c I).BState} (hi : BlockInv f c.structs s.1 s.2.1 s.2.2.1)
    (h : OneBlock (HLang c I) C f s (.next t)) : BlockInv f c.structs t.1 t.2.1 t.2.2.1 :=
  oneBlock_invW hP hi h


/-! ## The block states of a run -/

/-- The block states a run from `s₀` reaches, calls answered by `C`: each next one is where a
    block of the previous one goes. -/
inductive Reaches {c : H.Ctx} {I : ExecutionEnv} (C : CallRel (HLang c I)) (f : H.HFunc)
    (s₀ : (HLang c I).BState) : (HLang c I).BState → Prop
  | start : Reaches C f s₀ s₀
  | step {s t : (HLang c I).BState} :
      Reaches C f s₀ s → OneBlock (HLang c I) C f s (.next t) → Reaches C f s₀ t

theorem reaches_invW {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc} {T : DomTree}
    (hP : hPreWith f.skel T = true) {s₀ s : (HLang c I).BState} (hr : Reaches C f s₀ s)
    (h₀ : BlockInvW f T c.structs s₀.1 s₀.2.1 s₀.2.2.1) : BlockInvW f T c.structs s.1 s.2.1 s.2.2.1 := by
  induction hr with
  | start => exact h₀
  | step _ hx ih => exact oneBlock_invW hP ih hx

theorem reaches_inv {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc}
    (hP : hPre f = true) {s₀ s : (HLang c I).BState} (hr : Reaches C f s₀ s)
    (h₀ : BlockInv f c.structs s₀.1 s₀.2.1 s₀.2.2.1) : BlockInv f c.structs s.1 s.2.1 s.2.2.1 :=
  reaches_invW hP hr h₀

theorem Reaches.trans {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc}
    {s₀ s u : (HLang c I).BState} (h₁ : Reaches C f s₀ s) (h₂ : Reaches C f s u) :
    Reaches C f s₀ u := by
  induction h₂ with
  | start => exact h₁
  | step _ hx ih => exact .step ih hx

/-- The block states a run of the blocks passes through: the one it starts from, and those of
    the run after its first block. -/
inductive Through {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc} :
    ∀ {s : (HLang c I).BState} {o : (HLang c I).FO}, ExecBlocksO (HLang c I) C f s o →
      (HLang c I).BState → Prop
  | here {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C f s o) :
      Through h s
  | next {s t : (HLang c I).BState} {o : (HLang c I).FO} {h₁ : OneBlock (HLang c I) C f s (.next t)}
      {hr : ExecBlocksO (HLang c I) C f t o} {u : (HLang c I).BState} :
      Through hr u → Through (.next h₁ hr) u

/-- A block state a run passes through is reached from its start. -/
theorem Through.reaches {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc}
    {s u : (HLang c I).BState} {o : (HLang c I).FO} {h : ExecBlocksO (HLang c I) C f s o}
    (ht : Through h u) : Reaches C f s u := by
  induction ht with
  | here => exact .start
  | next _ ih => exact (Reaches.start.step ‹_›).trans ih

/-! ## Uses -/

/-- `o` evaluates in `env`, and if it is a variable, its value fits every type `f` declares it
    at. -/
def OperandOk (f : H.HFunc) (structs : List (String × List Ty)) (env : H.HEnv) (o : Operand) :
    Prop :=
  ∃ val, H.evalOp env o = some val ∧ ∀ v ty, o = .var v → f.Decl v ty → val.fitsIn structs ty = true

theorem operandOk_of_bound {f : H.HFunc} {env : H.HEnv} {o : Operand}
    (h : ∀ v, o = .var v → Bound f structs env v) : OperandOk f structs env o := by
  cases o with
  | var v =>
    obtain ⟨val, hval, hfit⟩ := h v rfl
    exact ⟨val, hval, fun v' ty hv hd => by cases hv; exact hfit ty hd⟩
  | imm bits n => exact ⟨.int bits n, rfl, fun _ _ h => nomatch h⟩

theorem stmt_usesW {f : H.HFunc} {T : DomTree} (hP : hPreWith f.skel T = true) {b k : Nat} {blk : H.HBlock}
    (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true) {s : H.HStmt}
    (hs : blk.body[k]? = some s) {env : H.HEnv} (hpi : PointInvW f T structs b k env) :
    ∀ o ∈ s.inst.args, OperandOk f structs env o := by
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  have hr' : (T.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  obtain ⟨_, hbody, _⟩ := ssa_block (hPreWith_ssa hP) hmem hr'
  intro o ho
  refine operandOk_of_bound fun v hov => ?_
  subst hov
  have hs' : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  have hu := hbody k _ hs' (.var v) ho
  have := useOkE_sound_of_check (hPreWith_ids hP) (ssa_euler (hPreWith_ssa hP)) hu
  rw [show blk.skel.id = b from hid] at this
  exact hpi v this

/-- At a point of a reachable block, every operand statement `k` uses evaluates, to a value that
    fits the declared type if it is a variable. -/
theorem stmt_uses {f : H.HFunc} (hP : hPre f = true) {b k : Nat} {blk : H.HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {s : H.HStmt}
    (hs : blk.body[k]? = some s) {env : H.HEnv} (hpi : PointInv f structs b k env) :
    ∀ o ∈ s.inst.args, OperandOk f structs env o :=
  stmt_usesW hP hb hr hs hpi

theorem term_usesW {f : H.HFunc} {T : DomTree} (hP : hPreWith f.skel T = true) {b : Nat} {blk : H.HBlock}
    (hb : f.block? b = some blk) (hr : (T.reach.find? b).isSome = true) {env : H.HEnv}
    (hpi : PointInvW f T structs b blk.body.length env) : ∀ o ∈ blk.term.args, OperandOk f structs env o := by
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  have hr' : (T.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  obtain ⟨_, _, hterm⟩ := ssa_block (hPreWith_ssa hP) hmem hr'
  intro o ho
  refine operandOk_of_bound fun v hov => ?_
  subst hov
  have hu := hterm (.var v) ho
  have := useOkE_sound_of_check (hPreWith_ids hP) (ssa_euler (hPreWith_ssa hP)) hu
  rw [show blk.skel.id = b from hid] at this
  have hl : blk.skel.body.length = blk.body.length := by simp [H.HBlock.skel]
  rw [hl] at this
  exact hpi v this

/-- At the terminator of a reachable block, every operand it reads evaluates, to a value that
    fits the declared type if it is a variable. -/
theorem term_uses {f : H.HFunc} (hP : hPre f = true) {b : Nat} {blk : H.HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {env : H.HEnv}
    (hpi : PointInv f structs b blk.body.length env) : ∀ o ∈ blk.term.args, OperandOk f structs env o :=
  term_usesW hP hb hr hpi

theorem phi_usesW {f : H.HFunc} {T : DomTree} (hP : hPreWith f.skel T = true) {env : H.HEnv} {p b : Nat}
    (hi : BlockInvW f T structs env (some p) b) {blk : H.HBlock} (hb : f.block? b = some blk) :
    ∀ φ ∈ blk.phis, ∀ op ∈ φ.incoming, op.2 = p → OperandOk f structs env op.1 := by
  obtain ⟨hpar, hr, hpr, _, hdefs⟩ := hi
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  have hr' : (T.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  obtain ⟨hphis, _, _⟩ := ssa_block (hPreWith_ssa hP) hmem hr'
  intro φ hφ op hop hp
  subst hp
  refine operandOk_of_bound fun v hov => ?_
  have hu := hphis φ hφ op hop hpr
  rw [hov] at hu
  rcases phiUseOkE_sound_of_check (hPreWith_ids hP) (ssa_euler (hPreWith_ssa hP)) hu with hv | ⟨d, ha, hdef⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
    exact hpar q hq
  · exact hdefs d v ha hdef

/-- Entering a reachable block from `p`, every operand its phis take from `p` evaluates, to a
    value that fits the declared type if it is a variable. -/
theorem phi_uses {f : H.HFunc} (hP : hPre f = true) {env : H.HEnv} {p b : Nat}
    (hi : BlockInv f structs env (some p) b) {blk : H.HBlock} (hb : f.block? b = some blk) :
    ∀ φ ∈ blk.phis, ∀ op ∈ φ.incoming, op.2 = p → OperandOk f structs env op.1 :=
  phi_usesW hP hi hb


/-- Each phi of a block has an operand from each predecessor: what `cfgOk` checks. -/
theorem phi_has_pred_cfg {F : Func} (hc : F.cfgOk = true) {q b : Nat} {qb blk : Block}
    (hqb : F.block? q = some qb) (hb : b ∈ qb.term.succs) (hblk : F.block? b = some blk) :
    ∀ φ ∈ blk.phis, (inc φ q).isSome = true := by
  intro φ hφ
  have hqm := List.mem_of_find?_eq_some hqb
  have hqid : qb.id = q := by simpa using List.find?_some hqb
  have hbm := List.mem_of_find?_eq_some hblk
  have hbid : blk.id = b := by simpa using List.find?_some hblk
  unfold Func.cfgOk at hc
  split at hc
  · cases hc
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  have hφc := (hc.2 blk hbm).2 φ hφ
  simp only [List.contains_iff_mem] at hφc
  have hp : q ∈ ((predMap F).find? blk.id).getD [] := by
    rw [hbid, ← hqid]; exact predMap_mem _ _ hqm hb
  obtain ⟨⟨o, q'⟩, hm, hq'⟩ := List.mem_map.mp (hφc.2 q hp)
  simp only at hq'
  subst hq'
  unfold inc
  rw [Option.isSome_map]
  exact List.find?_isSome.mpr ⟨(o, q'), hm, by simp⟩

theorem phi_operandW {f : H.HFunc} {T : DomTree} (hP : hPreWith f.skel T = true) {env : H.HEnv} {p b : Nat}
    (hi : BlockInvW f T structs env (some p) b) {blk : H.HBlock} (hb : f.block? b = some blk) :
    ∀ φ ∈ blk.phis, ∃ o, inc φ p = some o ∧ OperandOk f structs env o := by
  intro φ hφ
  obtain ⟨qb, hqb, hsucc⟩ := edge_skel.mp hi.2.2.2.1
  have hqbs : f.skel.block? p = some qb.skel := by rw [skel_block?, hqb]; rfl
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hsucc' : b ∈ qb.skel.term.succs := by simpa [H.HBlock.skel, skel_succs] using hsucc
  have hsome := phi_has_pred_cfg (hPreWith_cfgOk hP) hqbs hsucc' hbs φ hφ
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨o, ho, phi_usesW hP hi hb φ hφ (o, p) (inc_mem ho) rfl⟩

/-- Entering a reachable block from `p`, each phi has an operand from `p`, the one `enter`
    takes, and it evaluates, to a value that fits the declared type if it is a variable. -/
theorem phi_operand {f : H.HFunc} (hP : hPre f = true) {env : H.HEnv} {p b : Nat}
    (hi : BlockInv f structs env (some p) b) {blk : H.HBlock} (hb : f.block? b = some blk) :
    ∀ φ ∈ blk.phis, ∃ o, inc φ p = some o ∧ OperandOk f structs env o :=
  phi_operandW hP hi hb

/-- The whole body of a block, from the point before its first statement: the point before its
    terminator. -/
theorem body_inv {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc}
    (hP : hPre f = true) {b : Nat} {blk : H.HBlock} (hb : f.block? b = some blk)
    {env₁ env₂ : (HLang c I).Env} {st st₂ : (HLang c I).St}
    (h : ExecBodyO (HLang c I) C env₁ blk.body st (.cont env₂ st₂)) (h₀ : PointInv f c.structs b 0 env₁) :
    PointInv f c.structs b blk.body.length env₂ :=
  prefix_inv hP hb (post := []) (List.append_nil _).symm h h₀

/-- The definedness invariant.  Run a function `f` the check accepts from its entry, its
    parameters bound by the call, with calls answered by any `C`.  At every block state the run
    reaches (`Reaches`) and every point `(b, k)` of its block, every value whose definition
    dominates the point is bound to a value that fits the type `f` declares it at, and every
    operand the point uses evaluates (to a value of the declared type, for a variable). -/
theorem defined {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc}
    (hP : hPre f = true) {e : H.HBlock} (he : f.blocks.head? = some e) {args : List H.Val}
    {env₀ : H.HEnv} (hp : H.bindVals c.structs {} f.params args = some env₀) {st : H.State}
    {s : (HLang c I).BState} (hr : Reaches C f (env₀, none, e.id, st) s) {blk : H.HBlock}
    (hb : f.block? s.2.2.1 = some blk) {k : Nat} (hk : k ≤ blk.body.length)
    {env₁ env₂ : (HLang c I).Env} {st₂ : (HLang c I).St}
    (he₁ : (HLang c I).enter s.1 s.2.1 blk = some env₁)
    (hbody : ExecBodyO (HLang c I) C env₁ (blk.body.take k) s.2.2.2 (.cont env₂ st₂)) :
    PointInv f c.structs s.2.2.1 k env₂ ∧ ∀ o ∈ blk.usesAt k, OperandOk f c.structs env₂ o := by
  have hi := reaches_inv hP hr (entry_inv hP he hp)
  have hpi : PointInv f c.structs s.2.2.1 k env₂ := by
    have := prefix_inv hP hb (List.take_append_drop k blk.body).symm hbody (point_zero hP hi hb he₁)
    rwa [List.length_take, Nat.min_eq_left hk] at this
  refine ⟨hpi, fun o ho => ?_⟩
  unfold H.HBlock.usesAt at ho
  split at ho
  · next s' hs' => exact stmt_uses hP hb hi.reach hs' hpi o ho
  · next hs' =>
    have hkl : k = blk.body.length := by
      have := List.getElem?_eq_none_iff.mp hs'; omega
    subst hkl
    exact term_uses hP hb hi.reach hpi o ho

/-- `defined` for a whole run: a run of the blocks of a function `f` the check accepts from its
    entry state, its parameters bound by the call, passes only through block states that satisfy
    `BlockInv`. -/
theorem blockInv_run {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : H.HFunc}
    (hP : hPre f = true) {e : H.HBlock} (he : f.blocks.head? = some e) {args : List H.Val}
    {env₀ : H.HEnv} (hp : H.bindVals c.structs {} f.params args = some env₀) {st : H.State}
    {o : (HLang c I).FO} (hr : ExecBlocksO (HLang c I) C f (env₀, none, e.id, st) o)
    {u : (HLang c I).BState} (hu : Through hr u) : BlockInv f c.structs u.1 u.2.1 u.2.2.1 :=
  reaches_inv hP hu.reaches (entry_inv hP he hp)

end DefinedH

end Fe.Sonatina.Cfg
