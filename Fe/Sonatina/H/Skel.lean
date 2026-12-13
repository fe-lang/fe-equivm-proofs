import Fe.Sonatina.H.Syntax
import Fe.Sonatina.Steps.Wf

/-!
# Lightweight H syntax skeletons, operand maps, and per-function scopes

Pure executable definitions on `HFunc` (`skel`, `dom`, `ops`, `mapOps`, `ids`, `decls`, `hPre`,
`hPreWith`, `DomScope`, `natSet`, `idSet`, `tyMap`, `blockMap`, `defMap`) with no dependency on
`H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.H

open Fe.Sonatina Fe.Sonatina.Steps

/-! ## The function as machine IR syntax -/

/-- An instruction as one of the machine IR's syntax that reads the same operands: itself, or for
    one the machine IR has no constructor for, `evm_keccak256_words` (`gep`, `agg.make`),
    `memzero` (`evm_mload_bytes`) or `black_box` (`trunc_nuw`, `extract_value` with a constant
    index) of its operands. -/
def HInst.skel : HInst → Inst
  | .base i => i
  | .gep _ b idxs => .keccakWords (b :: idxs)
  | .mloadBytes a l => .memzero a l
  | .truncNuw a _ => .blackBox a
  | .aggMake _ args => .keccakWords (args.filterMap AggArg.operand?)
  | .extractConst agg _ => .blackBox agg
  | .enumMake _ _ args => .keccakWords (args.filterMap AggArg.operand?)
  | .enumTag a | .enumIsVariant a _ | .enumAssertVariant a _ | .enumExtract a _ _ => .blackBox a
  | .enumGetTag _ o | .enumAssertVariantRef _ o _ | .enumProj _ o _ _ => .blackBox o
  | .divOvf _ a b => .ovf .uaddo a b
  | .bswap a => .blackBox a
  | .objAlloc ty => .alloca ty
  | .objProj _ b idxs => .keccakWords (b :: idxs)
  | .objIndex _ b i => .keccakWords [b, i]
  | .objLoad _ o => .blackBox o
  | .objStore ty o v => .mstore o v ty
  | .objStoreV ty o v => .mstore o v ty
  | .objMaterializeStack _ o => .blackBox o
  | .constRef _ g => .symAddr g
  | .constProj _ b idxs => .keccakWords (b :: idxs)
  | .constIndex _ b i => .keccakWords [b, i]
  | .constLoad _ r => .blackBox r

/-- A terminator as one of the machine IR's syntax with the same successors and operands.

    The skeleton is read for these two facts only, its operand list (`Term.args`: `HTerm.uses`, rule S8's `notObserved`,
    `FnUnp.topnd`, `HFunc.skel`'s dominance and strict SSA, `wfH`'s operand checks, `HTerm.ops_eq_args`) and its successors
    (`Term.succs`: `DefinedH.skel_succs`); nothing looks at which terminator it is.  `Term` is the machine IR's own syntax, which
    every machine pass and its semantics match on, so the word terminals (`evm_return_word w`, `evm_revert_bare_word w`: one
    operand, no successor, no memory) have no constructor of their own here: their skeleton is `evm_selfdestruct w`, the machine
    terminator with the same operand list and successors.  `skel_returnWord`, `skel_revertBareWord` and `succs_returnWord`
    pin the two facts, so that a use of the kind would have to confront them; `H/Tests.lean` checks them too. -/
def HTerm.skel : HTerm → Term
  | .base t => t
  | .returnCode o l => .evmReturn o l
  | .revertWord s w => .evmRevert s w
  | .returnWord w | .revertBareWord w => .evmSelfDestruct w

/-- The skeleton of a word terminal reads its word and has no successor. -/
theorem HTerm.skel_returnWord (w : Operand) :
    (HTerm.returnWord w).skel.args = [w] ∧ (HTerm.returnWord w).skel.succs = [] ∧ (HTerm.returnWord w).succs = [] :=
  ⟨rfl, rfl, rfl⟩

theorem HTerm.skel_revertBareWord (w : Operand) :
    (HTerm.revertBareWord w).skel.args = [w] ∧ (HTerm.revertBareWord w).skel.succs = [] ∧
      (HTerm.revertBareWord w).succs = [] :=
  ⟨rfl, rfl, rfl⟩

/-- A block as the machine IR's syntax: `HFunc.skel` maps it over the blocks. -/
def HBlock.skel (b : HBlock) : Block :=
  { id := b.id, phis := b.phis, body := b.body.map fun s => ⟨s.dsts, s.inst.skel⟩,
    term := b.term.skel }

/-- The function as the machine IR's syntax: its control flow, definitions and uses. -/
def HFunc.skel (f : HFunc) : Func where
  name := f.name
  params := f.params
  rets := f.rets
  blocks := f.blocks.map fun b =>
    { id := b.id, phis := b.phis, body := b.body.map fun s => ⟨s.dsts, s.inst.skel⟩,
      term := b.term.skel }

/-- The operands an instruction reads. -/
def HInst.args (i : HInst) : List Operand := i.skel.args

/-- The operands a terminator reads. -/
def HTerm.args (t : HTerm) : List Operand := t.skel.args

/-- The operands the point before statement `k` of the block uses: statement `k`'s, or the
    terminator's for `k` the statement count. -/
def HBlock.usesAt (blk : HBlock) (k : Nat) : List Operand :=
  match blk.body[k]? with
  | some s => s.inst.args
  | none => blk.term.args

/-- The dominator tree of the skeleton: the one the check validates. -/
abbrev HFunc.dom (f : HFunc) : DomTree := domTree f.skel

/-- `HFunc`s whose blocks have identical ids and skeleton successors share the same dominator tree. -/
theorem HFunc.dom_eq_of_blocks {f g : HFunc}
    (h : f.blocks.map (fun b => (b.id, b.term.skel.succs)) =
      g.blocks.map (fun b => (b.id, b.term.skel.succs))) :
    f.dom = g.dom := by
  apply Steps.domTree_eq_of_cfg
  simpa [HFunc.skel, List.map_map, Function.comp_def] using h

/-! ## Operands, maps, and ids -/

/-- The operands an instruction of H reads. -/
def HInst.ops : HInst → List Operand
  | .base i => i.args
  | .gep _ b idxs => b :: idxs
  | .mloadBytes a l => [a, l]
  | .truncNuw a _ => [a]
  | .aggMake _ args => args.filterMap AggArg.operand?
  | .extractConst agg _ => [agg]
  | .enumMake _ _ args => args.filterMap AggArg.operand?
  | .enumTag a | .enumIsVariant a _ | .enumAssertVariant a _ | .enumExtract a _ _ => [a]
  | .enumGetTag _ o | .enumAssertVariantRef _ o _ | .enumProj _ o _ _ => [o]
  | .divOvf _ a b => [a, b]
  | .bswap a => [a]
  | .objAlloc _ => []
  | .objProj _ b idxs => b :: idxs
  | .objIndex _ b i => [b, i]
  | .objLoad _ o => [o]
  | .objStore _ o v => [o, v]
  | .objStoreV _ o v => [o, v]
  | .objMaterializeStack _ o => [o]
  | .constRef _ _ => []
  | .constProj _ b idxs => b :: idxs
  | .constIndex _ b i => [b, i]
  | .constLoad _ r => [r]

/-- The field with `g` applied to its operand, if it has one. -/
def AggArg.mapOp (g : Operand → Operand) : AggArg → AggArg
  | .op o => .op (g o)
  | .zero ty => .zero ty

/-- The instruction with `g` applied to each operand. -/
def HInst.mapOps (g : Operand → Operand) : HInst → HInst
  | .base i => .base (i.mapOps g)
  | .gep ty b idxs => .gep ty (g b) (idxs.map g)
  | .mloadBytes a l => .mloadBytes (g a) (g l)
  | .truncNuw a ty => .truncNuw (g a) ty
  | .aggMake ty args => .aggMake ty (args.map (AggArg.mapOp g))
  | .extractConst agg k => .extractConst (g agg) k
  | .enumMake name variant args => .enumMake name variant (args.map (AggArg.mapOp g))
  | .enumTag a => .enumTag (g a)
  | .enumIsVariant a variant => .enumIsVariant (g a) variant
  | .enumAssertVariant a variant => .enumAssertVariant (g a) variant
  | .enumExtract a variant idx => .enumExtract (g a) variant idx
  | .enumGetTag name o => .enumGetTag name (g o)
  | .enumAssertVariantRef name o variant => .enumAssertVariantRef name (g o) variant
  | .enumProj name o variant idx => .enumProj name (g o) variant idx
  | .divOvf op a b => .divOvf op (g a) (g b)
  | .bswap a => .bswap (g a)
  | .objAlloc ty => .objAlloc ty
  | .objProj ty b idxs => .objProj ty (g b) (idxs.map g)
  | .objIndex ty b i => .objIndex ty (g b) (g i)
  | .objLoad ty o => .objLoad ty (g o)
  | .objStore ty o v => .objStore ty (g o) (g v)
  | .objStoreV ty o v => .objStoreV ty (g o) (g v)
  | .objMaterializeStack ty o => .objMaterializeStack ty (g o)
  | .constRef ty n => .constRef ty n
  | .constProj ty b idxs => .constProj ty (g b) (idxs.map g)
  | .constIndex ty b i => .constIndex ty (g b) (g i)
  | .constLoad ty r => .constLoad ty (g r)

/-- The statement with `g` applied to each operand. -/
def HStmt.mapOps (g : Operand → Operand) (s : HStmt) : HStmt := ⟨s.dsts, s.inst.mapOps g⟩

/-- The operands a terminator of H reads. -/
def HTerm.ops : HTerm → List Operand
  | .base t => t.args
  | .returnCode o l => [o, l]
  | .revertWord s w => [s, w]
  | .returnWord w | .revertBareWord w => [w]

/-- The terminator with `g` applied to each operand. -/
def HTerm.mapOps (g : Operand → Operand) : HTerm → HTerm
  | .base t => .base (t.mapOps g)
  | .returnCode o l => .returnCode (g o) (g l)
  | .revertWord s w => .revertWord (g s) (g w)
  | .returnWord w => .returnWord (g w)
  | .revertBareWord w => .revertBareWord (g w)

/-- `HTerm.mapOps` preserves skeleton successors. -/
theorem HTerm.skel_succs_mapOps (g : Operand → Operand) (t : HTerm) :
    (t.mapOps g).skel.succs = t.skel.succs := by
  cases t with
  | base bt => cases bt <;> simp [HTerm.mapOps, Term.mapOps, HTerm.skel, Term.succs]
  | _ => rfl

/-- The phi with `g` applied to each operand. -/
def mapPhi (g : Operand → Operand) (φ : Phi) : Phi :=
  { φ with incoming := φ.incoming.map fun q => (g q.1, q.2) }

/-- The value ids an operand names. -/
def _root_.Fe.Sonatina.Operand.ids : Operand → List Nat
  | .var x => [x]
  | .imm _ _ => []

/-- Every value id a function names: parameters, phis (values and operands), statements (values
    and operands) and terminators' operands. -/
def HFunc.ids (f : HFunc) : List Nat :=
  f.params.map (·.1) ++ f.blocks.flatMap fun b =>
    b.phis.flatMap (fun φ => φ.dst :: φ.incoming.flatMap (·.1.ids)) ++
      b.body.flatMap (fun s => s.dsts.map (·.1) ++ s.inst.ops.flatMap Operand.ids) ++
      b.term.ops.flatMap Operand.ids

/-- The declared type of each value of the function: parameters, phis, statement results. -/
def Parse.declTypes (params : List (Nat × Ty)) (blocks : List HBlock) : List (Nat × Ty) :=
  params ++ blocks.flatMap fun b =>
    b.phis.map (fun p => (p.dst, p.ty)) ++ b.body.flatMap (·.dsts)

/-- The declared type of each value of `f`: parameters, phis, statement results (the table
    `wfH` and the readers look types up in). -/
def HFunc.decls (f : HFunc) : List (Nat × Ty) :=
  Parse.declTypes f.params f.blocks

/-- `f` declares the value `v` at type `ty`: a parameter, a phi, or a result of a statement. -/
def HFunc.Decl (f : HFunc) (v : Nat) (ty : Ty) : Prop :=
  (v, ty) ∈ f.decls

end Fe.Sonatina.H

namespace Fe.Sonatina.Cfg

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-- `hPre` from a precomputed skeleton and dominator tree. -/
def hPreWith (F : Func) (T : DomTree) : Bool :=
  match blockIdSet .empty F.blocks with
  | none => false
  | some B => cfgOkWithB B F && T.validWithB B F && ssa F T

theorem hPreWith_eq (F : Func) (T : DomTree) :
    hPreWith F T = (F.cfgOk && T.valid F && ssa F T) := by
  have hcfg := cfgOkWithB_eq F
  unfold hPreWith
  cases hB : blockIdSet .empty F.blocks with
  | none =>
    rw [hB] at hcfg
    dsimp only at hcfg ⊢
    rw [← hcfg]
    rfl
  | some B =>
    rw [hB] at hcfg
    dsimp only at hcfg ⊢
    rw [hcfg, DomTree.validWithB_eq hB]

/-- The check on a function of H: its skeleton's control flow is well formed, its dominator tree
    validates, and it is in strict SSA form over it. -/
def hPre (f : H.HFunc) : Bool :=
  hPreWith f.skel (domTree f.skel)

theorem hPre_cfgOk {f : H.HFunc} (h : hPre f = true) : f.skel.cfgOk = true := by
  unfold hPre at h; rw [hPreWith_eq] at h
  simp only [Bool.and_eq_true] at h; exact h.1.1

theorem hPre_valid {f : H.HFunc} (h : hPre f = true) : (domTree f.skel).valid f.skel = true := by
  unfold hPre at h; rw [hPreWith_eq] at h
  simp only [Bool.and_eq_true] at h; exact h.1.2

theorem hPre_ssa {f : H.HFunc} (h : hPre f = true) : ssa f.skel (domTree f.skel) = true := by
  unfold hPre at h; rw [hPreWith_eq] at h
  simp only [Bool.and_eq_true] at h; exact h.2

/-- Set membership via a `NatMap Unit` built from a list. -/
def natSet (l : List Nat) : NatMap Unit := NatMap.ofList (l.map (·, ()))

/-- Whether `x` is in the `NatMap` set `S`. -/
def inSet (S : NatMap Unit) (x : Nat) : Bool := (S.find? x).isSome

theorem natSet_find?_isSome (l : List Nat) (x : Nat) :
    inSet (natSet l) x = l.contains x := by
  simp only [inSet, natSet, NatMap.find?_ofList]
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.lookup, List.contains_cons]
    cases h : (x == a) with
    | true => rfl
    | false =>
      have h2 : (a == x) = false := by
        cases h' : (a == x) with
        | false => rfl
        | true =>
          have he := Nat.eq_of_beq_eq_true h'
          subst he; exact absurd (h.symm.trans (Nat.beq_refl _)) Bool.false_ne_true
      simp only [h2, Bool.false_or, ih]

theorem natSet_find?_isNone (l : List Nat) (x : Nat) :
    ((natSet l).find? x).isNone = !l.contains x := by
  rw [← natSet_find?_isSome l x, inSet]
  cases (natSet l).find? x <;> rfl

/-- The value ids of `f` as a `NatMap` set. -/
def _root_.Fe.Sonatina.H.HFunc.idSet (f : HFunc) : NatMap Unit := natSet f.ids

theorem HFunc.in_idSet (f : HFunc) (x : Nat) : inSet f.idSet x = f.ids.contains x :=
  natSet_find?_isSome f.ids x

theorem HFunc.not_in_idSet (f : HFunc) (x : Nat) : (f.idSet.find? x).isNone = !f.ids.contains x :=
  natSet_find?_isNone f.ids x

/-- The declared types of `f` as a `NatMap Ty`. -/
def _root_.Fe.Sonatina.H.HFunc.tyMap (f : HFunc) : NatMap Ty := NatMap.ofList f.decls

theorem HFunc.tyMap_find? (f : HFunc) (x : Nat) : f.tyMap.find? x = f.decls.lookup x :=
  NatMap.find?_ofList f.decls x

private theorem lookup_append {α β : Type} [BEq α] (l₁ l₂ : List (α × β)) (k : α) :
    (l₁ ++ l₂).lookup k = match l₁.lookup k with | some v => some v | none => l₂.lookup k := by
  induction l₁ with
  | nil => rfl
  | cons p t ih =>
    simp only [List.cons_append, List.lookup]
    cases (k == p.1) <;> simp [ih]

private theorem lookup_flatMap {α β γ : Type} [BEq β] (l : List α) (g : α → List (β × γ)) (k : β) :
    (l.flatMap g).lookup k = l.findSome? (fun a => (g a).lookup k) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.findSome?_cons, lookup_append, ih]
    cases (g a).lookup k <;> rfl

private theorem lookup_map_const {α β : Type} (l : List (Nat × α)) (v : β) (k : Nat) :
    (l.map fun d => (d.1, v)).lookup k = if l.any (·.1 == k) then some v else none := by
  induction l with
  | nil => rfl
  | cons d t ih =>
    simp only [List.map_cons, List.lookup, List.any_cons]
    by_cases h : k = d.1
    · subst h; simp
    · have h1 : (k == d.1) = false := beq_false_of_ne h
      have h2 : (d.1 == k) = false := beq_false_of_ne (Ne.symm h)
      simp only [h1, h2, ih, Bool.false_or]

private theorem findSome?_if_eq_find? {α β : Type} (l : List α) (p : α → Bool) (g : α → β) :
    l.findSome? (fun a => if p a then some (g a) else none) = (l.find? p).map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.findSome?_cons, List.find?_cons]
    cases p a <;> simp [ih]

/-- The blocks of `f` indexed by block id in a `NatMap`. -/
def _root_.Fe.Sonatina.H.HFunc.blockMap (f : HFunc) : NatMap HBlock :=
  NatMap.ofList (f.blocks.map fun b => (b.id, b))

theorem HFunc.blockMap_find? (f : HFunc) (b : Nat) : f.blockMap.find? b = f.block? b := by
  rw [HFunc.blockMap, NatMap.find?_ofList, HFunc.block?]
  induction f.blocks with
  | nil => rfl
  | cons blk rest ih =>
    simp only [List.map_cons, List.lookup, List.find?_cons]
    by_cases h : b = blk.id
    · subst h; simp
    · have h1 : (b == blk.id) = false := beq_false_of_ne h
      have h2 : (blk.id == b) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2, ih]

/-- Every statement of `f` indexed by each of its destination ids: `(blockId, idx, stmt)`. -/
def _root_.Fe.Sonatina.H.HFunc.defMap (f : HFunc) : NatMap (Nat × Nat × HStmt) :=
  NatMap.ofList (f.blocks.flatMap fun b => b.body.zipIdx.flatMap fun q =>
    q.1.dsts.map fun d => (d.1, (b.id, q.2, q.1)))

theorem HFunc.defMap_find? (f : HFunc) (x : Nat) :
    f.defMap.find? x =
      f.blocks.findSome? fun b =>
        (b.body.zipIdx.find? fun q => q.1.dsts.any (·.1 == x)).map fun q => (b.id, q.2, q.1) := by
  rw [HFunc.defMap, NatMap.find?_ofList, lookup_flatMap]
  congr 1; funext b
  rw [lookup_flatMap]
  have h1 : (fun q : HStmt × Nat => (q.1.dsts.map fun d => (d.1, (b.id, q.2, q.1))).lookup x) =
      (fun q : HStmt × Nat => if q.1.dsts.any (·.1 == x) then some (b.id, q.2, q.1) else none) :=
    funext fun q => lookup_map_const q.1.dsts (b.id, q.2, q.1) x
  rw [h1, findSome?_if_eq_find?]

theorem HFunc.defMap_mem {f : HFunc} {x ba ka : Nat} {s : HStmt} (h : f.defMap.find? x = some (ba, ka, s)) :
    ∃ blk ∈ f.blocks, blk.id = ba ∧ blk.body[ka]? = some s ∧ x ∈ s.dsts.map (·.1) := by
  rw [HFunc.defMap_find?] at h
  obtain ⟨b, hbm, hb⟩ := List.exists_of_findSome?_eq_some h
  cases hq : b.body.zipIdx.find? (fun q => q.1.dsts.any (·.1 == x)) with
  | none => rw [hq] at hb; cases hb
  | some q =>
    rw [hq] at hb
    obtain ⟨s', k'⟩ := q
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    have hmem := List.mem_of_find?_eq_some hq
    have hany := List.find?_some hq
    simp only [List.any_eq_true, beq_iff_eq] at hany
    obtain ⟨d, hd, rfl⟩ := hany
    exact ⟨b, hbm, rfl, List.mem_zipIdx_iff_getElem?.mp hmem, List.mem_map_of_mem hd⟩

theorem hPreWith_cfgOk {F : Func} {T : DomTree} (h : hPreWith F T = true) : F.cfgOk = true := by
  rw [hPreWith_eq] at h; simp only [Bool.and_eq_true] at h; exact h.1.1

theorem hPreWith_valid {F : Func} {T : DomTree} (h : hPreWith F T = true) : T.valid F = true := by
  rw [hPreWith_eq] at h; simp only [Bool.and_eq_true] at h; exact h.1.2

theorem hPreWith_ssa {F : Func} {T : DomTree} (h : hPreWith F T = true) : ssa F T = true := by
  rw [hPreWith_eq] at h; simp only [Bool.and_eq_true] at h; exact h.2

/-- Dominance scope of a function: skeleton, definitions, and dominator tree, computed once. -/
structure DomScope where
  skel : Func
  defs : NatMap Steps.Def
  dom : DomTree

def DomScope.of (f : HFunc) : DomScope :=
  let F := f.skel
  ⟨F, defsOf F, domTree F⟩

/-- Dominance scope reusing a precomputed dominator tree `T`. -/
def DomScope.ofWithDom (f : HFunc) (T : DomTree) : DomScope :=
  let F := f.skel
  ⟨F, defsOf F, T⟩

theorem DomScope.skel_of (f : HFunc) : (DomScope.of f).skel = f.skel := rfl
theorem DomScope.defs_of (f : HFunc) : (DomScope.of f).defs = defsOf f.skel := rfl
theorem DomScope.dom_of (f : HFunc) : (DomScope.of f).dom = f.dom := rfl
theorem DomScope.hPreWith_of (f : HFunc) : hPreWith (DomScope.of f).skel (DomScope.of f).dom = hPre f := rfl

end Fe.Sonatina.Cfg
