import Fe.Sonatina.Cfg.AddFresh
import Fe.Sonatina.Cfg.RelValid
import Fe.Sonatina.Stage3.Steps.PureSpec
import Fe.Sonatina.Stage3.Steps.SccpAlias

/-!
# Hoisting a pure statement to a dominating block (`s3/licm`, phase 1)

`licm` moves statements out of a loop to the end of a preheader block, keeping their ids and text.  The check infers the moved
statements by diffing the function before and after; no loop structure is needed.  A pure statement that never fails may be
computed in any block that dominates its old place, if its operands are available there.  This file proves that step, from the
existing pieces, in the direction a pass needs (the output refines the input), as two hops:

* **`g`** is the input with each moved in-loop statement's id `w` renamed to a fresh id (another hop).  `Move ⟨w, v, p⟩` says: the
  statement of `g` that defines `w` is copied, defining the original id `v`, to the end of block `p` (a preheader of `g`).
  `hoistAdd g ms` is `g1`, `g` with the copies appended in the order of `ms`.  A copy reads each moved id through its copy
  (`aliasOp`: `v₂ = gep w₁ …` is added as `v₂ = gep v₁ …`), so a statement may read another that moves; a copy listed before
  the copy it reads is not in scope there, and `hPre g1` refuses it.
* **Hop 1, `AddFresh`** (`Cfg/AddFresh.lean`, `addFresh_sim`): `g1` refines `g` when the added statements are fresh and `Pure`
  (no call, and every step of them gives values and keeps the state).  AddFresh's docstring: "It MAY be stuck: a stuck statement
  has no step, so `g` has no run from there and nothing needs matching."  `gep`, `sym_addr` and the `pureOne` instructions but
  `trunc_nuw` end in values or are stuck, never `ub` (`stepInst_pure_cases`), so each is `Pure` (`pure_of_pureInst`); `AddFresh.freshInst` (`agg.make`, `extract_value`)
  is not touched, and `AddOk` is built directly (`hoistAdd_ok`).
* **Hop 2, `AliasGen`** with a `DefFacts.DefSpec` client, as `CastAlias` and `SccpAlias` do it: the entries `w ↦ .var v` are
  located at the definition of `w` in `g1`, and `mapFunc L g1` replaces the uses of `w` by `v`.  The client's fact is
  `DefPoint (hoistSpec c g1) ∧ EnvFits ∧ DefPoint (Gvn.pureSpec c)`: wherever the result of a hoistable statement is in scope it is
  the statement's value `hoistVal` *at the current environment* (for any other `pureOne` statement, `pureVal` at the run's
  state), which is what makes the move independent of the loop: the copy and the old statement give the same value, because the
  value reads the environment at the operands only (and a state they keep) and `AliasPoint` makes the operands of the old
  statement read the same through the aliases.  The hop is at `Rel.eqSubV` (`FuncSimV`), see the state-reading statements below.

**What `hoistVal` is a function of.**  The environment alone, never the state, for the three classes (`classOk`):
* `gep (.ptr _) (var b) idxs` with ALL indices immediates: the base `.ptr blk o` gives `.ptr blk ((o + off) % 2 ^ 256)`, `.int _ n`
  gives `.int 256 ((n + off) % 2 ^ 256)`, with `off = gepOffset c.structs word baseTy idxs`; the word of an integer is its number
  whatever the state (`GepFold.gepOffset_congr`), so a variable index (a pointer's word depends on the state) is refused;
* `sym_addr s`: `c.symbol s`, the context only;
* `is_zero (var x)` when `x` is declared `.int n`, `n < 256`: by `EnvFits` its value is an integer, whose word is its number.
  At `i256` a variable may hold a pointer, whose word is state dependent: that `is_zero` is the other kind below.

**The other `pureOne` statements** (`entryOkW`: the `is_zero` of an `i256` variable, a binary operation, a comparison, a cast,
`evm_keccak256_words`, ...) may read the state: a pointer's word is the address of its block plus the offset.  Their value is the same
at every later state of a run whose environment is valid (`State.Ext.word`: an existing block keeps its address), which is
`Gvn.pureSpec`'s `stab`; so the definition fact of `pureSpec` is carried at the run's state, and the copy in the preheader and the
old statement in the loop give the same value.  The valid environments are what `Rel.eqSubV` carries (`AliasGen.ClientV`).  At
`Rel.eqSub` the hoist would be false: a pointer argument `.ptr 0 0` at a state with no block has the word 0; the loop then
allocates block 0 at an address `a ≥ 1`, and the `is_zero` in the loop gives 0 where the copy in the preheader gave 1.

**The check** (`hoistCheck g ms`): the fresh ids are distinct and not among `g`'s ids; each copy is a `pureInst` (so `Pure`);
`g1` is in strict SSA form (`hPre`: this is where the operands of each copy are required to be available at the end of
its block, and gives that each moved id is defined by exactly one statement); each move is well formed in `g1` (`entryOk`): the
statement of `w` has one result, is of the three classes or `pureOne`, the copy defines `v` alone, at the same type, with the same operands
read through the aliases, and `v` is in scope at the statement of `w` (`useOk`: the block of the copy dominates the old place).
No hypothesis on loops, calldata or the context.
-/

namespace Fe.Sonatina.Stage3.Place.LicmHoist

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AliasGen (LocatedDef AliasPoint same_stmt mem_of_idx completes_of_idx)
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.Gvn (pureSpec pureSupp pureOne pureVal pureSpec_not_call)
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem)
open Fe.Sonatina.Stage3.Place.SccpAlias (declsNodup_of_hPre)

/-! ## The instructions -/

/-- An immediate operand. -/
def isImm : Operand → Bool
  | .imm .. => true
  | .var _ => false

/-- The instructions a hoist moves, given the declarations `D` of the function. -/
def classOk (D : List (Nat × Ty)) : HInst → Bool
  | .gep (.ptr _) (.var _) idxs => idxs.all isImm
  | .base (.symAddr _) => true
  | .base (.isZero (.var x)) => match D.lookup x with
    | some (.int n) => decide (n < 256)
    | _ => false
  | _ => false

/-- The instructions a hoist moves, given the declarations `tys` in a map. -/
def classOkM (tys : Steps.NatMap Ty) : HInst → Bool
  | .gep (.ptr _) (.var _) idxs => idxs.all isImm
  | .base (.symAddr _) => true
  | .base (.isZero (.var x)) => match tys.find? x with
    | some (.int n) => decide (n < 256)
    | _ => false
  | _ => false

theorem classOkM_eq (g : HFunc) : classOkM g.tyMap = classOk (Cfg.declsOf g) := by
  funext i
  cases i with
  | gep bt b _ => cases bt <;> cases b <;> rfl
  | base bi =>
    cases bi with
    | isZero o => cases o <;> simp [classOkM, classOk, HFunc.tyMap_find?_declsOf]
    | _ => rfl
  | _ => rfl

/-- The value of a hoistable instruction at an environment: it reads the environment only at its operands, and the
    state not at all. -/
def hoistVal (c : H.Ctx) (e : HEnv) : HInst → Option H.Val
  | .gep baseTy base idxs =>
    match H.evalOp e base, idxs.mapM (H.evalOp e), baseTy with
    | some (.ptr blk o), some is, .ptr _ =>
      (gepOffset c.structs (Val.word fun _ => 0) baseTy is).map fun off => .ptr blk ((o + off) % 2 ^ 256)
    | some (.int _ n), some is, .ptr _ =>
      (gepOffset c.structs (Val.word fun _ => 0) baseTy is).map fun off => .int 256 ((n + off) % 2 ^ 256)
    | _, _, _ => none
  | .base (.symAddr s) => (c.symbol s).map fun p => .int 256 p.1
  | .base (.isZero a) => match H.evalOp e a with
    | some (.int _ n) => some (.int 1 (if n == 0 then 1 else 0))
    | _ => none
  | _ => none

theorem classOk_cases {D : List (Nat × Ty)} {i : HInst} (h : classOk D i = true) :
    (∃ pt b idxs, i = .gep (.ptr pt) (.var b) idxs ∧ idxs.all isImm = true) ∨ (∃ s, i = .base (.symAddr s)) ∨
      ∃ x n, i = .base (.isZero (.var x)) ∧ D.lookup x = some (.int n) ∧ n < 256 := by
  unfold classOk at h
  split at h
  · next pt b idxs => exact .inl ⟨pt, b, idxs, rfl, h⟩
  · next s => exact .inr (.inl ⟨s, rfl⟩)
  · next x =>
    split at h
    · next n hn => exact .inr (.inr ⟨x, n, rfl, hn, of_decide_eq_true h⟩)
    · cases h
  · cases h

/-- The value an immediate operand evaluates to. -/
def immVal : Operand → H.Val
  | .imm bits n => .int bits n
  | .var _ => .int 0 0

theorem mapM_imm {e : HEnv} :
    ∀ {idxs : List Operand}, idxs.all isImm = true → idxs.mapM (H.evalOp e) = some (idxs.map immVal)
  | [], _ => rfl
  | o :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.mapM_cons, mapM_imm h.2]
    rcases o with x | ⟨bits, v⟩
    · simp [isImm] at h
    · simp [H.evalOp, immVal]

/-- A `gep` of a variable base with immediate indices that gives values gives `hoistVal`. -/
theorem hoistVal_gep_run {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {vals : List H.Val} {pt : Ty}
    {b : Nat} {idxs : List Operand} (hall : idxs.all isImm = true)
    (hi : H.stepInst c I e st (.gep (.ptr pt) (.var b) idxs) = .ok vals st') :
    ∃ w, hoistVal c e (.gep (.ptr pt) (.var b) idxs) = some w ∧ vals = [w] := by
  have hm := mapM_imm (e := e) hall
  have hoff : ∀ ty, gepOffset c.structs st.word ty (idxs.map immVal) =
      gepOffset c.structs (Val.word fun _ => 0) ty (idxs.map immVal) := fun ty =>
    GepFold.gepOffset_congr c.structs _ ty fun v hv => by
      obtain ⟨o, -, rfl⟩ := List.mem_map.mp hv
      rcases o with _ | ⟨bits, _⟩ <;> rfl
  have hsc : (idxs.map immVal).all H.Val.isScalar = true := by
    rw [List.all_eq_true]
    intro v hv
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hv
    rcases o with _ | ⟨bits, _⟩ <;> rfl
  cases hx : H.evalOp e (.var b) with
  | none => simp [H.stepInst, hx] at hi
  | some x =>
    cases x <;> simp_all [H.stepInst, hoistVal, H.Val.isScalar] <;>
      cases hg : gepOffset c.structs (Val.word fun _ => 0) (.ptr pt) (idxs.map immVal) <;> simp_all

/-- An `is_zero` of a variable declared narrower than 256 bits that gives values gives `hoistVal`: its operand fits its
    declaration, so it is an integer, whose word is its number. -/
theorem hoistVal_isZero_run {c : H.Ctx} {I : ExecutionEnv} {g : HFunc} {e : HEnv} {st st' : H.State}
    {vals : List H.Val} {x n : Nat} (hQ : EnvFits c.structs g e) (hD : (Cfg.declsOf g).lookup x = some (.int n))
    (hn : n < 256) (hi : H.stepInst c I e st (.base (.isZero (.var x))) = .ok vals st') :
    ∃ w, hoistVal c e (.base (.isZero (.var x))) = some w ∧ vals = [w] := by
  cases hx : e[x]? with
  | none => simp [H.stepInst, H.evalOp, hx] at hi
  | some v =>
    obtain ⟨k, rfl, -⟩ := FoldRules.fit_int (hQ x _ v (Steps.mem_of_lookup (l := Cfg.declsOf g) hD) hx) (by omega)
    simp_all [H.stepInst, H.evalOp, hoistVal, H.Val.isScalar, H.State.word, H.Val.word]

/-- A `sym_addr` that gives values gives `hoistVal`. -/
theorem hoistVal_symAddr_run {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {vals : List H.Val}
    {s : String} (hi : H.stepInst c I e st (.base (.symAddr s)) = .ok vals st') :
    ∃ w, hoistVal c e (.base (.symAddr s)) = some w ∧ vals = [w] := by
  cases hs : c.symbol s <;> simp_all [H.stepInst, hoistVal]

/-- Reading the operands through a map that keeps their values keeps the value. -/
theorem hoistVal_mapOps {c : H.Ctx} {e₁ e₂ : HEnv} {g : Operand → Operand} {D : List (Nat × Ty)} {i : HInst}
    (hc : classOk D i = true) (h : ∀ o ∈ i.ops, H.evalOp e₁ (g o) = H.evalOp e₂ o) :
    hoistVal c e₁ (i.mapOps g) = hoistVal c e₂ i := by
  rcases classOk_cases hc with ⟨pt, b, idxs, rfl, -⟩ | ⟨s, rfl⟩ | ⟨x, n, rfl, -⟩
  · simp only [HInst.mapOps, hoistVal]
    rw [h (.var b) (by simp [HInst.ops]),
      mapM_agree (H.evalOp e₁) (H.evalOp e₂) g idxs fun o ho => h o (by simp [HInst.ops, ho])]
  · rfl
  · simp only [HInst.mapOps, Inst.mapOps, hoistVal]
    rw [h (.var x) (by simp [HInst.ops, Inst.args])]

/-- `hoistVal` reads the environment at the operands only. -/
theorem hoistVal_agree {c : H.Ctx} {e e' : HEnv} {D : List (Nat × Ty)} {i : HInst} (hc : classOk D i = true)
    (h : ∀ o ∈ i.ops, ∀ x ∈ o.ids, e'[x]? = e[x]?) : hoistVal c e' i = hoistVal c e i := by
  have := hoistVal_mapOps (c := c) (e₁ := e') (e₂ := e) (g := fun o => o) hc fun o ho => by
    cases o with
    | imm _ _ => rfl
    | var x => exact h (.var x) ho x (by simp [Operand.ids])
  rwa [hinst_mapOps_id] at this

/-! ## Purity -/

/-- The instructions an added statement may be: `gep`, `sym_addr` and the `pureOne` instructions but `trunc_nuw` (which is `ub`
    on a value that does not fit), which end in values or are stuck, never `ub` (`stepInst_pure_cases`). -/
def pureInst : HInst → Bool
  | .gep .. | .base (.symAddr _) | .base (.bin ..) | .base (.cmp ..) | .base (.isZero _) | .base (.not _) | .base (.neg _)
  | .base (.sat ..) | .base (.cast ..) | .base (.select ..) | .base (.blackBox _) | .base (.keccakWords _) | .bswap _ => true
  | _ => false

theorem stepInst_pure_cases {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst}
    (h : pureInst i = true) {r : H.IRes} (hr : H.stepInst c I e st i = r) :
    (∃ vs, r = .ok vs st) ∨ ∃ w, r = .stuck w := by
  unfold pureInst at h
  split at h <;> (try cases h) <;> simp only [H.stepInst] at hr <;> repeat' split at hr
  all_goals first | exact .inl ⟨_, hr.symm⟩ | exact .inr ⟨_, hr.symm⟩

/-- A statement of a `pureInst` instruction is `Pure` (`AddFresh.Pure`): it is no call, and every step of it gives values and
    keeps the state. -/
theorem pure_of_pureInst {c : H.Ctx} {I : ExecutionEnv} {s : HStmt} (h : pureInst s.inst = true) :
    AddFresh.Pure c I s := by
  refine ⟨fun g as hc => by rw [hc] at h; simp [pureInst] at h, ?_⟩
  intro e st r hs
  cases hs with
  | ok hi =>
    rcases stepInst_pure_cases h hi with ⟨vs, hv⟩ | ⟨w, hw⟩
    · cases hv; exact ⟨_, rfl⟩
    · cases hw
  | exit hi => rcases stepInst_pure_cases h hi with ⟨vs, hv⟩ | ⟨w, hv⟩ <;> cases hv
  | ub hi => rcases stepInst_pure_cases h hi with ⟨vs, hv⟩ | ⟨w, hv⟩ <;> cases hv
  | alloca hs' => rw [hs'] at h; simp [pureInst] at h
  | objAlloc hs' => rw [hs'] at h; simp [pureInst] at h
  | malloc hs' => rw [hs'] at h; simp [pureInst] at h
  | exhausted hs' => rw [hs'] at h; simp [pureInst] at h

/-! ## The definitions -/

/-- The statements the definition fact speaks of: one result, an instruction of the three classes. -/
def hoistSupp (D : List (Nat × Ty)) (s : HStmt) : Bool :=
  match s.dsts with
  | [_] => classOk D s.inst
  | _ => false

theorem hoistSupp_spec {D : List (Nat × Ty)} {s : HStmt} (h : hoistSupp D s = true) :
    (∃ t ty, s.dsts = [(t, ty)]) ∧ classOk D s.inst = true := by
  unfold hoistSupp at h
  split at h
  · next d hd =>
    obtain ⟨t, ty⟩ := d
    exact ⟨⟨t, ty, hd⟩, h⟩
  · cases h

/-- The definitions of the statements of `g` of the three classes: each defines its value `hoistVal`, which reads the environment
    at the operands only, and the state not at all.  The one fact a run needs is `EnvFits` (`Q`): an `is_zero` of a variable
    declared narrower than 256 bits reads an integer, whose word is its number whatever the state. -/
def hoistSpec (c : H.Ctx) (g : HFunc) : DefSpec c where
  supp s := hoistSupp (Cfg.declsOf g) s
  val s e _ := hoistVal c e s.inst
  Q e := EnvFits c.structs g e
  single {s} h := (hoistSupp_spec h).1
  run {I e st st' s vals} h hQ hs := by
    have hc := (hoistSupp_spec h).2
    cases hs with
    | ok hi =>
      rcases classOk_cases hc with ⟨pt, b, idxs, hi', hall⟩ | ⟨sy, hi'⟩ | ⟨x, n, hi', hD, hn⟩
      · rw [hi'] at hi ⊢
        exact hoistVal_gep_run hall hi
      · rw [hi'] at hi ⊢
        exact hoistVal_symAddr_run hi
      · rw [hi'] at hi ⊢
        exact hoistVal_isZero_run hQ hD hn hi
    | alloca hs' => rw [hs'] at hc; simp [classOk] at hc
    | objAlloc hs' => rw [hs'] at hc; simp [classOk] at hc
    | malloc hs' => rw [hs'] at hc; simp [classOk] at hc
  agree {s e e' _} h hn := hoistVal_agree (hoistSupp_spec h).2 hn
  stab _ _ _ := rfl

/-! ## The moves -/

/-- One hoisted statement: the statement of `g` that defines `w` is copied, defining the fresh id `v`, to the end of the body of
    block `p`. -/
structure Move where
  /-- The id the statement defines in `g`. -/
  w : Nat
  /-- The fresh id of the copy. -/
  v : Nat
  /-- The block the copy goes to. -/
  p : Nat
  deriving DecidableEq, Repr

/-- The aliases of the moves: the uses of each `w` read its copy `v`. -/
def aliasesOf (ms : List Move) : List (Nat × Operand) := ms.map fun m => (m.w, .var m.v)

/-- The first statement of `g` that defines `w`: its block, its place in the block, the statement. -/
def locate (g : HFunc) (w : Nat) : Option (Nat × Nat × HStmt) :=
  g.blocks.findSome? fun b => (b.body.zipIdx.find? fun q => q.1.dsts.any (·.1 == w)).map fun q => (b.id, q.2, q.1)

/-- The copy of the statement of `m.w`: its one result is `m.v`, of the type of `m.w`, and its operands are read through the
    aliases `L`, so that a statement may read another that moves (`none` for no such statement, or one with other results). -/
def copyOf (g : HFunc) (L : List (Nat × Operand)) (m : Move) : Option HStmt :=
  match locate g m.w with
  | some (_, _, ⟨[(_, ty)], i⟩) => some ⟨[(m.v, ty)], i.mapOps (aliasOp L)⟩
  | _ => none

/-- `copyOf` reading a precomputed `defMap`. -/
def copyOfM (dm : Steps.NatMap (Nat × Nat × HStmt)) (L : List (Nat × Operand)) (m : Move) : Option HStmt :=
  match dm.find? m.w with
  | some (_, _, ⟨[(_, ty)], i⟩) => some ⟨[(m.v, ty)], i.mapOps (aliasOp L)⟩
  | _ => none

theorem copyOfM_eq (g : HFunc) (L : List (Nat × Operand)) (m : Move) : copyOfM g.defMap L m = copyOf g L m := by
  simp [copyOfM, copyOf, locate, HFunc.defMap_find?]

/-- `copyOfM` reading a precomputed `NatMap` for `L` (`copyOfMM_eq`). -/
def copyOfMM (dm : Steps.NatMap (Nat × Nat × HStmt)) (LM : Steps.NatMap Operand) (m : Move) : Option HStmt :=
  match dm.find? m.w with
  | some (_, _, ⟨[(_, ty)], i⟩) => some ⟨[(m.v, ty)], i.mapOps (ImmFold.aliasOpM LM)⟩
  | _ => none

theorem copyOfMM_eq (dm : Steps.NatMap (Nat × Nat × HStmt)) (L : List (Nat × Operand)) (m : Move) :
    copyOfMM dm (.ofList L) m = copyOfM dm L m := by
  simp [copyOfMM, copyOfM, ImmFold.aliasOpM_eq]

/-- `g` with the copies of the moves appended, in the order of `ms`, to the bodies of the blocks they go to. -/
def hoistAdd (g : HFunc) (ms : List Move) : HFunc :=
  let L := aliasesOf ms
  let dm := g.defMap
  { g with blocks := g.blocks.map fun b =>
      { b with body := b.body ++ (ms.filter (·.p == b.id)).filterMap (copyOfM dm L) } }

/-- `hoistAdd` reusing precomputed `defMap` and `NatMap` for `aliasesOf ms` (`hoistAddM_eq`). -/
def hoistAddM (dm : Steps.NatMap (Nat × Nat × HStmt)) (LM : Steps.NatMap Operand) (g : HFunc) (ms : List Move) : HFunc :=
  { g with blocks := g.blocks.map fun b =>
      { b with body := b.body ++ (ms.filter (·.p == b.id)).filterMap (copyOfMM dm LM) } }

theorem hoistAddM_eq (g : HFunc) (ms : List Move) :
    hoistAddM g.defMap (.ofList (aliasesOf ms)) g ms = hoistAdd g ms := by
  unfold hoistAddM hoistAdd
  congr 1
  congr 1; funext b
  congr 1; congr 1
  congr 1; funext m
  exact copyOfMM_eq g.defMap (aliasesOf ms) m

/-- `hoistAdd` preserves the dominator tree of `g`. -/
theorem dom_hoistAdd (g : HFunc) (ms : List Move) : (hoistAdd g ms).dom = g.dom := by
  apply HFunc.dom_eq_of_blocks
  simp only [hoistAdd, List.map_map, Function.comp_def]

/-! ## The check -/

/-- The entry `w ↦ var v` of the aliases `L` is well formed in `g` for the instructions `cls` accepts: a statement `sw` defines `w`
    alone, is of `cls`, and has `v` in scope (`v` is defined before it, in the same block or in a dominating one); a statement `sv`
    defines `v` alone, at the type of `w`, is `sw` with its operands read through `L`, and is of `cls`. -/
def entryOkBy (cls : HInst → Bool) (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (L : List (Nat × Operand)) (w v : Nat) : Bool :=
  match dm.find? w, dm.find? v with
  | some (bw, kw, sw), some (_, _, sv) =>
    match sw.dsts with
    | [(w', ty)] =>
      w' == w && cls sw.inst && Steps.useOkE D T bw kw (.var v) &&
        decide (sv.dsts = [(v, ty)]) && decide (sv.inst = sw.inst.mapOps (aliasOp L)) && cls sv.inst
    | _ => false
  | _, _ => false

/-- `entryOkBy` using a precomputed `NatMap` for `L` (`entryOkByM_eq`). -/
def entryOkByM (cls : HInst → Bool) (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (LM : Steps.NatMap Operand) (w v : Nat) : Bool :=
  match dm.find? w, dm.find? v with
  | some (bw, kw, sw), some (_, _, sv) =>
    match sw.dsts with
    | [(w', ty)] =>
      w' == w && cls sw.inst && Steps.useOkE D T bw kw (.var v) &&
        decide (sv.dsts = [(v, ty)]) && decide (sv.inst = sw.inst.mapOps (ImmFold.aliasOpM LM)) && cls sv.inst
    | _ => false
  | _, _ => false

theorem entryOkByM_eq (cls : HInst → Bool) (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def)
    (T : Steps.DomTree) (L : List (Nat × Operand)) (w v : Nat) :
    entryOkByM cls dm D T (.ofList L) w v = entryOkBy cls dm D T L w v := by
  simp only [entryOkByM, entryOkBy, ImmFold.aliasOpM_eq]

/-- `entryOkBy` for the three classes. -/
def entryOk (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (tys : Steps.NatMap Ty)
    (L : List (Nat × Operand)) (w v : Nat) : Bool := entryOkBy (classOkM tys) dm D T L w v

/-- `entryOk` using a precomputed `NatMap` for `L` (`entryOkM_eq`). -/
def entryOkM (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (tys : Steps.NatMap Ty)
    (LM : Steps.NatMap Operand) (w v : Nat) : Bool := entryOkByM (classOkM tys) dm D T LM w v

theorem entryOkM_eq (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (tys : Steps.NatMap Ty) (L : List (Nat × Operand)) (w v : Nat) :
    entryOkM dm D T tys (.ofList L) w v = entryOk dm D T tys L w v :=
  entryOkByM_eq (classOkM tys) dm D T L w v

/-- `entryOkBy` for the `pureOne` statements, whose value may read the state (an operand that holds a pointer: `pureVal`). -/
def entryOkW (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (L : List (Nat × Operand)) (w v : Nat) : Bool := entryOkBy pureOne dm D T L w v

/-- `entryOkW` using a precomputed `NatMap` for `L` (`entryOkWM_eq`). -/
def entryOkWM (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (LM : Steps.NatMap Operand) (w v : Nat) : Bool := entryOkByM pureOne dm D T LM w v

theorem entryOkWM_eq (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (L : List (Nat × Operand)) (w v : Nat) :
    entryOkWM dm D T (.ofList L) w v = entryOkW dm D T L w v :=
  entryOkByM_eq pureOne dm D T L w v

/-- The aliases `L` of `g` replace a value by a value of the same instruction, in scope where it is defined: `g` is in strict SSA
    form and every entry is `w ↦ var v` with `entryOk` or `entryOkW`.  The check of the alias half of a hoist (`hoistCheck`) and of `gvn`. -/
def aliasesOk (g : HFunc) (L : List (Nat × Operand)) : Bool :=
  let S := DomScope.of g
  let dm := g.defMap
  let tys := g.tyMap
  let LM : Steps.NatMap Operand := .ofList L
  hPreWith S.skel S.dom && L.all fun p => match p.2 with
    | .var v => entryOkM dm S.defs S.dom tys LM p.1 v || entryOkWM dm S.defs S.dom LM p.1 v
    | .imm .. => false

/-- `aliasesOk` reusing a precomputed dominator tree `T` and alias map `LM` for `g` (`aliasesOkWithDomM_eq`). -/
def aliasesOkWithDomM (T : Steps.DomTree) (g : HFunc) (L : List (Nat × Operand)) (LM : Steps.NatMap Operand) : Bool :=
  let S := DomScope.ofWithDom g T
  let dm := g.defMap
  let tys := g.tyMap
  hPreWith S.skel S.dom && L.all fun p => match p.2 with
    | .var v => entryOkM dm S.defs S.dom tys LM p.1 v || entryOkWM dm S.defs S.dom LM p.1 v
    | .imm .. => false

theorem aliasesOkWithDomM_eq {T : Steps.DomTree} {g : HFunc} {L : List (Nat × Operand)} (hT : T = g.dom) :
    aliasesOkWithDomM T g L (.ofList L) = aliasesOk g L := by
  subst hT; rfl

/-- `aliasesOk` reusing a precomputed dominator tree `T` for `g` (`aliasesOkWithDom_eq`). -/
def aliasesOkWithDom (T : Steps.DomTree) (g : HFunc) (L : List (Nat × Operand)) : Bool :=
  aliasesOkWithDomM T g L (.ofList L)

theorem aliasesOkWithDom_eq {T : Steps.DomTree} {g : HFunc} {L : List (Nat × Operand)} (hT : T = g.dom) :
    aliasesOkWithDom T g L = aliasesOk g L :=
  aliasesOkWithDomM_eq hT

/-- The check: the fresh ids are distinct and unused in `g`; each copy is of the three classes (so `Pure`); `g1 = hoistAdd g ms`
    is in strict SSA form (each operand of a copy is available at the end of its block, where it is added) and each move is well
    formed in it (`aliasesOk`). -/
def hoistCheck (g : HFunc) (ms : List Move) : Bool :=
  let ids := g.idSet
  let L := aliasesOf ms
  let dm := g.defMap
  decide (ms.map (·.v)).Nodup && ms.all (fun m => (ids.find? m.v).isNone) &&
    ms.all (fun m => (copyOfM dm L m).all fun s => pureInst s.inst) &&
      aliasesOk (hoistAdd g ms) L

/-- `hoistCheck` reusing precomputed `T = g1.dom`, `dm = g.defMap`, `L = aliasesOf ms`, `LM = .ofList L`,
    and `g1 = hoistAdd g ms`, with `O(n log n)` distinctness check (`hoistCheck_of_hoistCheckWithDom`). -/
def hoistCheckWithDom (T : Steps.DomTree) (dm : Steps.NatMap (Nat × Nat × HStmt)) (L : List (Nat × Operand))
    (LM : Steps.NatMap Operand) (g1 g : HFunc) (ms : List Move) : Bool :=
  let ids := g.idSet
  Steps.distinct (ms.map (·.v)) && ms.all (fun m => (ids.find? m.v).isNone) &&
    ms.all (fun m => (copyOfMM dm LM m).all fun s => pureInst s.inst) &&
      aliasesOkWithDomM T g1 L LM

theorem hoistCheck_of_hoistCheckWithDom {T : Steps.DomTree} {g1 g : HFunc} {ms : List Move}
    (hg1 : g1 = hoistAdd g ms) (hT : T = g1.dom)
    (h : hoistCheckWithDom T g.defMap (aliasesOf ms) (.ofList (aliasesOf ms)) g1 g ms = true) :
    hoistCheck g ms = true := by
  subst hg1
  unfold hoistCheckWithDom at h
  unfold hoistCheck
  simp only [Bool.and_eq_true, copyOfMM_eq, aliasesOkWithDomM_eq hT] at h ⊢
  exact ⟨⟨⟨decide_eq_true (Steps.distinct_nodup h.1.1.1), h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- Why `hoistCheck` refuses `g` and `ms`, as a short reason (nothing is proved about it). -/
def whyHoist (g : HFunc) (ms : List Move) : Option String :=
  let L := aliasesOf ms
  let g1 := hoistAdd g ms
  if !decide (ms.map (·.v)).Nodup then some "two moves have the same fresh id"
  else if ms.any (fun m => g.ids.contains m.v) then some "a fresh id is already used in the function"
  else if ms.any (fun m => (copyOf g L m).isNone) then
    some "a moved id is defined by no statement, or by one with not exactly one result"
  else if ms.any (fun m => !(copyOf g L m).all fun s => pureInst s.inst) then
    some "a moved statement is not a gep, a sym_addr, or a pure statement of one value other than a trunc_nuw"
  else if !hPre g1 then some "the function with the copies added is not in strict SSA form"
  else ms.findSome? fun m =>
    match locate g1 m.w with
    | none => some "a moved id is defined by no statement"
    | some (b, k, sw) =>
      match sw.dsts with
      | [(_, ty)] =>
        if !(classOk (Cfg.declsOf g1) sw.inst || pureOne sw.inst) then
          some "a moved statement is not a gep of a variable base with immediate indices, a sym_addr, or a pure statement of one value"
        else if !g1.blocks.any (fun b' => b'.body.any fun sv =>
            decide (sv.dsts = [(m.v, ty)]) && decide (sv.inst = sw.inst.mapOps (aliasOp L)) &&
              (classOk (Cfg.declsOf g1) sv.inst || pureOne sv.inst)) then
          some "a copy is not in the function"
        else if !useOk (Steps.defsOf g1.skel) g1.dom b k (.var m.v) then
          some "a copy does not dominate the statement it replaces"
        else none
      | _ => some "a moved statement has not exactly one result"

/-- The entry `w ↦ var v` is well formed in `g1`, as `entryOkBy cls` reads it. -/
def EntryWfBy (cls : HInst → Bool) (g1 : HFunc) (L : List (Nat × Operand)) (w v : Nat) : Prop :=
  ∃ (b k : Nat) (blk : HBlock) (sw : HStmt) (bv kv : Nat) (blkv : HBlock) (sv : HStmt) (ty : Ty),
    g1.block? b = some blk ∧ blk.body[k]? = some sw ∧ sw.dsts = [(w, ty)] ∧ cls sw.inst = true ∧
    DomAt g1.skel g1.dom b k v ∧
    g1.block? bv = some blkv ∧ blkv.body[kv]? = some sv ∧ sv.dsts = [(v, ty)] ∧ sv.inst = sw.inst.mapOps (aliasOp L) ∧
    cls sv.inst = true

/-- `EntryWfBy` for the three classes, as `entryOk` reads it. -/
def EntryWf (g1 : HFunc) (L : List (Nat × Operand)) (w v : Nat) : Prop := EntryWfBy (classOk (Cfg.declsOf g1)) g1 L w v

/-- `EntryWfBy` for the `pureOne` statements, as `entryOkW` reads it. -/
def EntryWfW (g1 : HFunc) (L : List (Nat × Operand)) (w v : Nat) : Prop := EntryWfBy pureOne g1 L w v

theorem entryWfBy_of_entryOkBy {cls : HInst → Bool} {g1 : HFunc} (hP : hPre g1 = true) {L : List (Nat × Operand)}
    {w v : Nat} (h : entryOkBy cls g1.defMap (Steps.defsOf g1.skel) g1.dom L w v = true) : EntryWfBy cls g1 L w v := by
  unfold entryOkBy at h
  cases hdw : g1.defMap.find? w with
  | none => simp [hdw] at h
  | some pw =>
    cases hdv : g1.defMap.find? v with
    | none => simp [hdw, hdv] at h
    | some pv =>
      obtain ⟨bw, kw, sw⟩ := pw
      obtain ⟨bv, kv, sv⟩ := pv
      simp only [hdw, hdv] at h
      obtain ⟨blkw, hbwm, hbwId, hsw, -⟩ := HFunc.defMap_mem hdw
      obtain ⟨blkv, hbvm, hbvId, hsv, -⟩ := HFunc.defMap_mem hdv
      split at h
      · next w' ty hd =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨hw, hc⟩, hu⟩, hsvd⟩, hsvi⟩, hsvc⟩ := h
        exact ⟨bw, kw, blkw, sw, bv, kv, blkv, sv, ty,
          hbwId ▸ hblock?_of_mem hP hbwm, hsw, by rw [hd, hw], hc,
          Steps.useOkE_sound (hPre_ids hP) (hPre_valid hP) hu,
          hbvId ▸ hblock?_of_mem hP hbvm, hsv, hsvd, hsvi, hsvc⟩
      · cases h

theorem entryWf_of_entryOk {g1 : HFunc} (hP : hPre g1 = true) {L : List (Nat × Operand)} {w v : Nat}
    (h : entryOk g1.defMap (Steps.defsOf g1.skel) g1.dom g1.tyMap L w v = true) : EntryWf g1 L w v := by
  unfold entryOk at h
  rw [classOkM_eq] at h
  exact entryWfBy_of_entryOkBy hP h

theorem entryWfW_of_entryOkW {g1 : HFunc} (hP : hPre g1 = true) {L : List (Nat × Operand)} {w v : Nat}
    (h : entryOkW g1.defMap (Steps.defsOf g1.skel) g1.dom L w v = true) : EntryWfW g1 L w v :=
  entryWfBy_of_entryOkBy hP h

/-- A well formed entry is located at the statement that defines it. -/
theorem EntryWfBy.defLocated {cls : HInst → Bool} {g1 : HFunc} {L : List (Nat × Operand)} {w v : Nat}
    (h : EntryWfBy cls g1 L w v) : AliasGen.DefLocated g1 w (.var v) := by
  obtain ⟨b, k, blk, sw, -, -, -, -, _, hb, hs, hd, -, hdom, -⟩ := h
  exact ⟨b, k, blk, sw, hb, hs, by simp [hd], fun x hx => by cases hx; exact hdom⟩

/-- Each entry of `L` is `w ↦ var v` with `v` well formed in `g1`, for the three classes or for the `pureOne` statements. -/
def AliasWf (g1 : HFunc) (L : List (Nat × Operand)) : Prop :=
  ∀ w o, L.lookup w = some o → ∃ v, o = .var v ∧ (EntryWf g1 L w v ∨ EntryWfW g1 L w v)

/-- What `aliasesOk` accepting says. -/
theorem aliasWf_of_aliasesOk {g : HFunc} {L : List (Nat × Operand)} (h : aliasesOk g L = true) :
    hPre g = true ∧ AliasWf g L := by
  simp only [aliasesOk, entryOkM_eq, entryOkWM_eq, DomScope.of, Bool.and_eq_true, List.all_eq_true] at h
  have hP : hPre g = true := h.1
  refine ⟨hP, fun w o hl => ?_⟩
  have hw := h.2 (w, o) (Steps.mem_of_lookup hl)
  cases o with
  | imm bits n => cases hw
  | var v =>
    refine ⟨v, rfl, ?_⟩
    rcases Bool.or_eq_true_iff.mp hw with h1 | h1
    · exact .inl (entryWf_of_entryOk hP h1)
    · exact .inr (entryWfW_of_entryOkW hP h1)

/-! ## The aliases, a client of `AliasGen` -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {g1 : HFunc} {L : List (Nat × Operand)}

theorem AliasWf.locatedDef (hW : AliasWf g1 L) : LocatedDef g1 L := fun w o hl => by
  obtain ⟨v, rfl, hE⟩ := hW w o hl
  rcases hE with hE | hE <;> exact EntryWfBy.defLocated hE

/-- A statement that gives values and defines `w`, of an entry `w ↦ var v` well formed for the three classes, gives `v`'s value:
    `v` is in scope there, defines the value of the same instruction (`val`), and `val` reads the operands through the aliases as
    it reads them. -/
theorem hid_entry (hP : hPre g1 = true) (hC : AliasGen.Covered g1 L) {w v : Nat} (hE : EntryWf g1 L w v) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : g1.block? b = some blk) (hr : (g1.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val} (hα : AliasPoint g1 L b k e)
    (hd : DefPoint (hoistSpec c g1) g1 b k e st) (hfit : EnvFits c.structs g1 e) (hst : HStep c I e st s (.ok vals st'))
    {j : Nat} (hj : (s.dsts[j]?).map (·.1) = some w) : ∃ x, vals[j]? = some x ∧ H.evalOp e (.var v) = some x := by
  obtain ⟨bw, kw, blkw, sw, bv, kv, blkv, sv, ty, hbw, hsw, hdw, hcw, hdom, hbv, hsv, hdv, hiv, hcv⟩ := hE
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbw hsw (by simp [hdw]) hb hs (mem_of_idx hj)
  obtain rfl : j = 0 := by
    cases j with
    | zero => rfl
    | succ j => simp [hdw] at hj
  have hsuppv : (hoistSpec c g1).supp sv = true := by simp [hoistSpec, hoistSupp, hdv, hcv]
  have hsuppw : (hoistSpec c g1).supp s = true := by simp [hoistSpec, hoistSupp, hdw, hcw]
  obtain ⟨-, wv, hev, hval⟩ := hd bv kv blkv sv hbv hsv hsuppv v (by simp [hdv]) hdom
  obtain ⟨w', hw', hvals⟩ := (hoistSpec c g1).run hsuppw hfit hst
  have hag := AliasGen.stmt_agree hP hC hb hr hs hα
  have hv : hoistVal c e sv.inst = hoistVal c e s.inst := by
    rw [hiv]
    exact hoistVal_mapOps hcw hag
  have hval' : hoistVal c e sv.inst = some wv := hval
  have hw'' : hoistVal c e s.inst = some w' := hw'
  rw [hv, hw''] at hval'
  have hwe : w' = wv := Option.some.inj hval'
  exact ⟨wv, by simp [hvals, hwe], hev⟩

/-- A statement that gives values and defines `w`, of an entry `w ↦ var v` well formed for the `pureOne` statements, gives `v`'s
    value: `v` is in scope there, its statement is the same instruction of the same operands (read through the aliases), and the
    definition fact of `pureSpec` says `v` holds `pureVal` of it at the state the statement runs in. -/
theorem hid_entryW (hP : hPre g1 = true) (hC : AliasGen.Covered g1 L) {w v : Nat} (hE : EntryWfW g1 L w v) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : g1.block? b = some blk) (hr : (g1.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val} (hα : AliasPoint g1 L b k e)
    (hd : DefPoint (pureSpec c) g1 b k e st) (hst : HStep c I e st s (.ok vals st'))
    {j : Nat} (hj : (s.dsts[j]?).map (·.1) = some w) : ∃ x, vals[j]? = some x ∧ H.evalOp e (.var v) = some x := by
  obtain ⟨bw, kw, blkw, sw, bv, kv, blkv, sv, ty, hbw, hsw, hdw, hcw, hdom, hbv, hsv, hdv, hiv, hcv⟩ := hE
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbw hsw (by simp [hdw]) hb hs (mem_of_idx hj)
  obtain rfl : j = 0 := by
    cases j with
    | zero => rfl
    | succ j => simp [hdw] at hj
  have hsuppv : (pureSpec c).supp sv = true := by simp [pureSpec, pureSupp, hdv, hcv]
  have hsuppw : (pureSpec c).supp s = true := by simp [pureSpec, pureSupp, hdw, hcw]
  obtain ⟨-, wv, hev, hval⟩ := hd bv kv blkv sv hbv hsv hsuppv v (by simp [hdv]) hdom
  obtain ⟨w', hw', hvals⟩ := (pureSpec c).run hsuppw trivial hst
  have hag := AliasGen.stmt_agree hP hC hb hr hs hα
  have hv : pureVal c e st sv.inst = pureVal c e st s.inst := by
    rw [hiv]
    unfold pureVal
    rw [stepInst_mapOps c default st (aliasOp L) s.inst hag]
  have hval' : pureVal c e st sv.inst = some wv := hval
  have hw'' : pureVal c e st s.inst = some w' := hw'
  rw [hv, hw''] at hval'
  have hwe : w' = wv := Option.some.inj hval'
  exact ⟨wv, by simp [hvals, hwe], hev⟩

/-- A statement that gives values and defines an aliased id gives its alias's value (`hid_entry`, `hid_entryW`). -/
theorem hid_hoist (hP : hPre g1 = true) (hW : AliasWf g1 L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g1.block? b = some blk) (hr : (g1.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e : HEnv} {st st' : H.State} {vals : List H.Val} (hα : AliasPoint g1 L b k e)
    (hd : DefPoint (hoistSpec c g1) g1 b k e st) (hdp : DefPoint (pureSpec c) g1 b k e st) (hfit : EnvFits c.structs g1 e)
    (hst : HStep c I e st s (.ok vals st')) :
    ∀ v o, L.lookup v = some o → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w := by
  intro w o hl j hj
  obtain ⟨v, rfl, hE | hE⟩ := hW w o hl
  · exact hid_entry hP (hW.locatedDef.covered hP) hE hb hr hs hα hd hfit hst hj
  · exact hid_entryW hP (hW.locatedDef.covered hP) hE hb hr hs hα hdp hst hj

/-- A call defines no aliased id. -/
theorem hid_call (hP : hPre g1 = true) (hW : AliasWf g1 L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g1.block? b = some blk) (hs : blk.body[k]? = some s) {f : String} {as : List Operand}
    (hsi : s.inst = .base (.call f as)) {v : Nat} {o : Operand} (hl : L.lookup v = some o)
    (hvm : v ∈ s.dsts.map (·.1)) : False := by
  obtain ⟨u, rfl, hE⟩ := hW v o hl
  rcases hE with ⟨bw, kw, blkw, sw, -, -, -, -, _, hbw, hsw, hdw, hcw, -⟩ | ⟨bw, kw, blkw, sw, -, -, -, -, _, hbw, hsw, hdw, hcw, -⟩ <;>
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbw hsw (by simp [hdw]) hb hs hvm
    rw [hsi] at hcw
    simp [classOk, pureOne] at hcw

theorem hoistSpec_not_call {s : HStmt} {f : String} {as : List Operand} (hsi : s.inst = .base (.call f as))
    (h : (hoistSpec c g1).supp s = true) : False := by
  have := (hoistSupp_spec h).2
  rw [hsi] at this
  simp [classOk] at this

/-- The definitions of the hoistable statements (`hoistSpec`, at every state: `hoistVal` reads none), the declared types, and the
    definitions of the `pureOne` statements at the run's state (`pureSpec`, for the statements whose value may read the state), along a run: the
    client of the aliases at `SimInv.eqSubV`.  Through a statement or a call the state-reading fact moves to the new state first
    (`DefFacts.defPoint_stab`, with `EnvValid` of the environment before it), then past the statement. -/
def client (hP : hPre g1 = true) (hW : AliasWf g1 L) : AliasGen.ClientV g1 L c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := (∀ st, DefPoint (hoistSpec c g1) g1 b k e st) ∧ EnvFits c.structs g1 e ∧ DefPoint (pureSpec c) g1 b k e st
  stepOk hb hr hs _ hV hd hst hbv _ hadv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
        let ⟨w, hw, hv⟩ := (hoistSpec c g1).run hsupp hd.2.1 hst; ⟨w, hw, hv⟩,
      EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.1 hbv,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.2 hV.1 hadv) hbv fun hsupp => by
        obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
        exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩⟩
  stepCall hb hr hs _ hV hd hsi hbv _ hadv _ :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp => (hoistSpec_not_call hsi hsupp).elim,
      EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.1 hbv,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.2 hV.1 hadv) hbv fun hsupp =>
        (pureSpec_not_call hsi hsupp).elim⟩
  hidStep hb hr hs hα _ hd hst hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv (hid_hoist hP hW hb hr hs hα (hd.1 _) hd.2.2 hd.2.1 hst)
  hidCall hb hr hs _ _ _ hsi hbv := completes_of_idx hP hW.locatedDef.mix hb hr hs hbv
    fun _ _ hl _ hj => (hid_call hP hW hb hs hsi hl (mem_of_idx hj)).elim
  Pb e st prev _ := (∀ st, DefBlk (hoistSpec c g1) g1 e st prev) ∧ EnvFits c.structs g1 e ∧ DefBlk (pureSpec c) g1 e st prev
  zero hb hi _ _ hpb he :=
    ⟨fun _ => DefFacts.defPoint_zero hP hb hi (hpb.1 _) he,
      EnvFits.enter (declsNodup_of_hPre hP) (List.mem_of_find?_eq_some hb) hpb.2.1 (by rw [← enter_eq c I]; exact he),
      DefFacts.defPoint_zero hP hb hi hpb.2.2 he⟩
  edge hb _ _ _ hd _ := ⟨fun _ => DefFacts.defPoint_edge hb (hd.1 _), hd.2.1, DefFacts.defPoint_edge hb hd.2.2⟩
  init _ hbv _ := ⟨(fun _ _ hp => by cases hp), EnvFits.entry (I := I) (declsNodup_of_hPre hP) hbv, (fun _ hp => by cases hp)⟩

/-- The uses of the aliased ids replaced by their aliases at `Rel.eqSubV`: the same behaviour, for the calls that keep pointers valid. -/
theorem aliasSimV (hP : hPre g1 = true) (hW : AliasWf g1 L) (c : H.Ctx) (I : ExecutionEnv) : FuncSimV c I (mapFunc L g1) g1 :=
  AliasGen.aliasSimV_gen hP hW.locatedDef.located (hW.locatedDef.covered hP) (client hP hW)

/-- The aliases `aliasesOk` accepts: the uses of each aliased id replaced by the alias, at `Rel.eqSubV`: the same behaviour, for the
    calls that keep pointers valid, with no hypothesis on the context.  The value of each of the three classes is a function of the
    environment (`hoistVal`), that of another `pureOne` statement of the environment and the state (`pureVal`), and the same at
    every later state of a run whose environment is valid.  This is the alias half of a hoist (`hoistAliasSim`). -/
theorem aliasSim_of_aliasesOk {g : HFunc} {L : List (Nat × Operand)} (h : aliasesOk g L = true) (c : H.Ctx)
    (I : ExecutionEnv) : FuncSimV c I (mapFunc L g) g :=
  aliasSimV (aliasWf_of_aliasesOk h).1 (aliasWf_of_aliasesOk h).2 c I

end sim

/-! ## The copies are added (`AddFresh`) -/

/-- Elements that satisfy `P` put in after the end of a list. -/
theorem added_append {α : Type} {P : α → Prop} {adds : List α} (h : ∀ a ∈ adds, P a) :
    ∀ s : List α, AddFresh.Added P s (s ++ adds)
  | [] => by
    induction adds with
    | nil => exact .nil
    | cons a adds ih =>
      exact .add (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  | a :: s => .keep (added_append h s)

theorem copyOf_dsts {g : HFunc} {L : List (Nat × Operand)} {m : Move} {s : HStmt} (h : copyOf g L m = some s) :
    ∃ ty, s.dsts = [(m.v, ty)] := by
  unfold copyOf at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · cases h

/-- The copies are added to the blocks of `g`: fresh, and `Pure`. -/
theorem hoistAdd_ok {g : HFunc} {ms : List Move} (h : hoistCheck g ms = true) (c : H.Ctx) (I : ExecutionEnv) :
    AddFresh.AddOk c I g (hoistAdd g ms) := by
  simp only [hoistCheck, HFunc.not_in_idSet, copyOfM_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨-, hfresh⟩, hpure⟩, -⟩ := h
  refine ⟨rfl, List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun b _ => ⟨rfl, rfl, ?_, ?_⟩)⟩
  · simpa using added_append (P := AddFresh.FreshPhi g) (adds := []) (by simp) b.phis
  · refine added_append (fun s' hs' => ?_) b.body
    obtain ⟨m, hm, hcp⟩ := List.mem_filterMap.mp hs'
    rw [copyOfM_eq] at hcp
    obtain ⟨ty, hty⟩ := copyOf_dsts hcp
    refine ⟨fun d hd => ?_, pure_of_pureInst ?_⟩
    · rw [hty] at hd
      simpa [List.mem_singleton.mp hd] using hfresh m (List.mem_of_mem_filter hm)
    · simpa [hcp] using hpure m (List.mem_of_mem_filter hm)

/-! ## The refinements -/

/-- The uses of the moved ids replaced by their copies in `hoistAdd g ms`: the same behaviour, for any calls. -/
theorem hoistAliasSim {g : HFunc} {ms : List Move} (h : hoistCheck g ms = true) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSimV c I (mapFunc (aliasesOf ms) (hoistAdd g ms)) (hoistAdd g ms) := by
  simp only [hoistCheck, Bool.and_eq_true] at h
  exact aliasSim_of_aliasesOk h.2 c I

/-- `g` with the copies added and the uses of the moved ids replaced by them refines `g`.  No hypothesis on loops, calldata
    or the context: the check is dominance and purity. -/
theorem hoistSim {g : HFunc} {ms : List Move} (h : hoistCheck g ms = true) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSimV c I (mapFunc (aliasesOf ms) (hoistAdd g ms)) g :=
  FuncSimV.trans (hoistAliasSim h c I) (FuncSim.ofEqSub (AddFresh.addFresh_sim (hoistAdd_ok h c I)))

end Fe.Sonatina.Stage3.Place.LicmHoist
