import Fe.Sonatina.H.MemoryFacts
import Fe.Sonatina.H.Sem

/-!
# A run never resizes a block or moves one

The blocks of H's memory only grow in number: a write changes the cells of a block and no block's size or address, an
allocation adds a block.  `State.Ext st st₁`: `st₁` has every block of `st`, with the same size, the same number of cells
and the same address word.  An instruction that goes on (`stepInst`) gives such a state (`stepInst_ext`), so does every
step of a run: a run of statements, of blocks, of a function, calls included (`Cfg/RunFacts.lean`).  What a pass needs of this is that a block it saw allocated (`evm_malloc 32`)
is still a block of 32 bytes later in the run, whatever the statements in between do, and that the word of a pointer into
a block that exists is the same in every later state (`State.Ext.word`).  A pointer into a block that does not exist yet has
the default address `0`, so that half of the fact is about the value, `Val.inBlocks`, not about the run.

An instruction H gains costs one line here at most (`ext_inst`, as `np_inst` in `NoPanic.lean`).
-/

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina

/-- The size of block `b` and the number of its cells, if `st` has the block. -/
def State.dims (st : State) (b : Nat) : Option (Nat × Nat) :=
  st.blocks[b]?.map fun blk => (blk.size, blk.bytes.size)

/-- `st₁` has every block of `st`, with the same size, the same number of cells and the same address word. -/
structure State.Ext (st st₁ : State) : Prop where
  size_le : st.blocks.size ≤ st₁.blocks.size
  dims : ∀ b, b < st.blocks.size → st₁.dims b = st.dims b
  addr : ∀ b, b < st.blocks.size → st₁.addrOf b = st.addrOf b

theorem State.Ext.refl (st : State) : st.Ext st := ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem State.Ext.trans {st st₁ st₂ : State} (h₁ : st.Ext st₁) (h₂ : st₁.Ext st₂) : st.Ext st₂ :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun b hb => (h₂.2 b (Nat.lt_of_lt_of_le hb h₁.1)).trans (h₁.2 b hb),
    fun b hb => (h₂.3 b (Nat.lt_of_lt_of_le hb h₁.1)).trans (h₁.3 b hb)⟩

theorem State.Ext.world {st st₁ : State} (h : st.Ext st₁) (w : World) : st.Ext { st₁ with world := w } :=
  ⟨h.1, h.2, h.3⟩

theorem State.Ext.heapReq {st st₁ : State} (h : st.Ext st₁) (n : Nat) : st.Ext { st₁ with heapReq := n } :=
  ⟨h.1, h.2, h.3⟩

theorem dims_write (st : State) (r : Range) (cs : List MByte) (b : Nat) :
    (st.write r cs).dims b = st.dims b := by
  cases r with
  | empty => rfl
  | «at» d o =>
    simp only [State.dims, write_blocks_get?, Option.map_map]
    cases st.blocks[b]? with
    | none => rfl
    | some blk =>
      simp only [Option.map_some, Function.comp_apply]
      split
      · rw [foldl_set_size]
      · rfl

theorem State.Ext.write {st st₁ : State} (h : st.Ext st₁) (r : Range) (cs : List MByte) :
    st.Ext (st₁.write r cs) := by
  refine ⟨?_, fun b hb => ?_, fun b hb => ?_⟩
  · cases r with
    | empty => exact h.1
    | «at» d o => rw [write_blocks_size]; exact h.1
  · rw [dims_write]; exact h.2 b hb
  · rw [addrOf_write]; exact h.3 b hb

theorem State.Ext.writeBytes {st st₁ : State} (h : st.Ext st₁) (r : Range) (bs : ByteArray) :
    st.Ext (st₁.writeBytes r bs) := State.Ext.write h r _

theorem State.Ext.alloc {st st₁ : State} (h : st.Ext st₁) (k : BlockKind) (n a : Nat) (fresh : List UInt8) :
    st.Ext (st₁.alloc k n a fresh) := by
  refine ⟨?_, fun b hb => ?_, fun b hb => ?_⟩
  · have := h.1
    simp only [State.alloc, Array.size_push]
    omega
  · have hb₁ : b < st₁.blocks.size := Nat.lt_of_lt_of_le hb h.1
    have hne : ¬ b = st₁.blocks.size := by omega
    simp only [State.dims, alloc_get?, hne, ite_false]
    exact h.2 b hb
  · have hb₁ : b < st₁.blocks.size := Nat.lt_of_lt_of_le hb h.1
    have hne : ¬ b = st₁.blocks.size := by omega
    simp only [addrOf_alloc, hne, ite_false]
    exact h.3 b hb

theorem State.Ext.allocObj {st st₁ : State} (h : st.Ext st₁) (n a : Nat) (fresh : List UInt8) :
    st.Ext (st₁.allocObj n a fresh) := by
  refine ⟨?_, fun b hb => ?_, fun b hb => ?_⟩
  · have := h.1
    rw [allocObj_size]
    omega
  · have hb₁ : b < st₁.blocks.size := Nat.lt_of_lt_of_le hb h.1
    have hne : ¬ b = st₁.blocks.size := by omega
    simp only [State.dims, allocObj_get?, hne, ite_false]
    exact h.2 b hb
  · have hb₁ : b < st₁.blocks.size := Nat.lt_of_lt_of_le hb h.1
    have hne : ¬ b = st₁.blocks.size := by omega
    simp only [addrOf_allocObj, hne, ite_false]
    exact h.3 b hb

/-- The value, if a pointer, is into one of the first `n` blocks: a block that exists when there are `n`. -/
def Val.inBlocks : Val → Nat → Prop
  | .ptr b _, n => b < n
  | _, _ => True

theorem Val.inBlocks_int (bits v n : Nat) : (Val.int bits v).inBlocks n := trivial

theorem Val.inBlocks.mono {v : Val} {n m : Nat} (h : v.inBlocks n) (hle : n ≤ m) : v.inBlocks m := by
  cases v <;> simp only [Val.inBlocks] at h ⊢
  omega

theorem State.Ext.inBlocks {st st₁ : State} (h : st.Ext st₁) {v : Val} (hv : v.inBlocks st.blocks.size) :
    v.inBlocks st₁.blocks.size := hv.mono h.1

/-- The word of a value that is no pointer to a block that does not exist yet is the same in every later state of a run. -/
theorem State.Ext.word {st st₁ : State} (h : st.Ext st₁) {v : Val} (hv : v.inBlocks st.blocks.size) :
    st₁.word v = st.word v := by
  cases v with
  | ptr b o =>
    simp only [Val.inBlocks] at hv
    simp only [State.word, Val.word, h.3 b hv]
  | int bits n => rfl
  | agg vs => rfl
  | cref ty g path => rfl

/-- An instruction's result keeps the blocks: it is not a state, or the state has `st`'s blocks. -/
def IRes.Ext : IRes → State → Prop
  | .ok _ st₁, st => st.Ext st₁
  | _, _ => True

theorem liftFe_ext {α : Type} (I : ExecutionEnv) (st : State) (m : FeM α) (k : α → State → IRes)
    (hk : ∀ a w, (k a { st with world := w }).Ext st) : (liftFe I st m k).Ext st := by
  unfold liftFe
  split
  · trivial
  · trivial
  · next a w h => exact hk a w

/-- The leaves of `ext_ires`: what closes a goal without splitting it. -/
macro "ext_leaf" : tactic => `(tactic| first
  | exact trivial
  | (simp only [IRes.Ext]; done)
  | exact State.Ext.refl _
  | exact State.Ext.refl _ |>.write _ _
  | exact (State.Ext.refl _).write _ _
  | exact (State.Ext.refl _).writeBytes _ _
  | exact (State.Ext.refl _).world _
  | exact ((State.Ext.refl _).world _).write _ _
  | exact ((State.Ext.refl _).world _).writeBytes _ _)

theorem callH_ext (I : ExecutionEnv) (st : State) (ar : Range) (al : Nat) (rr : Range) (rl : UInt256)
    (fe : ByteArray → FeM (UInt256 × ByteArray)) : (callH I st ar al rr rl fe).Ext st := by
  unfold callH
  split
  · trivial
  · refine liftFe_ext _ _ _ _ fun a w => ?_
    rcases a with ⟨z, o⟩
    exact ((State.Ext.refl _).world _).writeBytes _ _

theorem evmH_ext (I : ExecutionEnv) (st : State) (op : EvmOp) (args : List Val) :
    (evmH I st op args).Ext st := by
  unfold evmH
  dsimp only
  repeat' first
    | ext_leaf
    | exact callH_ext _ _ _ _ _ _ _
    | refine liftFe_ext _ _ _ _ fun _ _ => ?_
    | split

/-- Prove `(stepInst ..).Ext st`: split the matches and close each leaf. -/
macro "ext_ires" : tactic => `(tactic| repeat' first
  | exact evmH_ext _ _ _ _
  | ext_leaf
  | refine liftFe_ext _ _ _ _ fun _ _ => ?_
  | split)

/-- Prove `(stepInst c I env st (constructor ..)).Ext st`: unfold the match on the instruction, then `ext_ires`. -/
macro "ext_inst" : tactic => `(tactic| (unfold stepInst; dsimp only; ext_ires))

theorem stepInst_ext_bin (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (bop : BinOp) (a b : Operand) :
    (stepInst c I env st (.base (.bin bop a b))).Ext st := by
  ext_inst

theorem stepInst_ext_cmp (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (cop : CmpOp) (a b : Operand) :
    (stepInst c I env st (.base (.cmp cop a b))).Ext st := by
  ext_inst

theorem stepInst_ext_isZero (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.isZero a))).Ext st := by
  ext_inst

theorem stepInst_ext_not (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.not a))).Ext st := by
  ext_inst

theorem stepInst_ext_neg (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.neg a))).Ext st := by
  ext_inst

theorem stepInst_ext_clz (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.clz a))).Ext st := by
  ext_inst

theorem stepInst_ext_ctz (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.ctz a))).Ext st := by
  ext_inst

theorem stepInst_ext_ovf (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (oop : OvfOp) (a b : Operand) :
    (stepInst c I env st (.base (.ovf oop a b))).Ext st := by
  ext_inst

theorem stepInst_ext_sat (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (sop : SatOp) (a b : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.sat sop a b ty))).Ext st := by
  ext_inst

theorem stepInst_ext_cast (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (cop : CastOp) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.cast cop a ty))).Ext st := by
  ext_inst

theorem stepInst_ext_select (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (cnd a b : Operand) :
    (stepInst c I env st (.base (.select cnd a b))).Ext st := by
  ext_inst

theorem stepInst_ext_evm (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (eop : EvmOp) (args : List Operand) :
    (stepInst c I env st (.base (.evm eop args))).Ext st := by
  ext_inst

theorem stepInst_ext_mload (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.mload a ty))).Ext st := by
  ext_inst

theorem stepInst_ext_mstore (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a v : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.mstore a v ty))).Ext st := by
  ext_inst

theorem stepInst_ext_memzero (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (d l : Operand) :
    (stepInst c I env st (.base (.memzero d l))).Ext st := by
  ext_inst

theorem stepInst_ext_malloc (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.malloc a))).Ext st := by
  ext_inst

theorem stepInst_ext_alloca (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) :
    (stepInst c I env st (.base (.alloca ty))).Ext st := by
  ext_inst

theorem stepInst_ext_symAddr (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (s : String) :
    (stepInst c I env st (.base (.symAddr s))).Ext st := by
  ext_inst

theorem stepInst_ext_symSize (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (s : String) :
    (stepInst c I env st (.base (.symSize s))).Ext st := by
  ext_inst

theorem stepInst_ext_funcPtr (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (f : String) :
    (stepInst c I env st (.base (.funcPtr f))).Ext st := by
  ext_inst

theorem stepInst_ext_blackBox (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.blackBox a))).Ext st := by
  ext_inst

theorem stepInst_ext_insertValue (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a b d : Operand) :
    (stepInst c I env st (.base (.insertValue a b d))).Ext st := by
  ext_inst

theorem stepInst_ext_extractValue (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a b : Operand) :
    (stepInst c I env st (.base (.extractValue a b))).Ext st := by
  ext_inst

theorem stepInst_ext_keccakWords (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ws : List Operand) :
    (stepInst c I env st (.base (.keccakWords ws))).Ext st := by
  ext_inst

theorem stepInst_ext_call (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (g : String) (args : List Operand) :
    (stepInst c I env st (.base (.call g args))).Ext st := by
  ext_inst

theorem stepInst_ext_gep (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.gep baseTy base idxs)).Ext st := by
  ext_inst

theorem stepInst_ext_mloadBytes (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a l : Operand) :
    (stepInst c I env st (.mloadBytes a l)).Ext st := by
  ext_inst

theorem stepInst_ext_truncNuw (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.truncNuw a ty)).Ext st := by
  ext_inst

theorem stepInst_ext_aggMake (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (args : List AggArg) :
    (stepInst c I env st (.aggMake ty args)).Ext st := by
  ext_inst

theorem stepInst_ext_extractConst (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) (idx : Nat) :
    (stepInst c I env st (.extractConst a idx)).Ext st := by
  ext_inst

theorem stepInst_ext_enumMake (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (name : String)
    (variant : Nat) (args : List AggArg) :
    (stepInst c I env st (.enumMake name variant args)).Ext st := by
  ext_inst

theorem stepInst_ext_enumTag (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.enumTag a)).Ext st := by
  ext_inst

theorem stepInst_ext_enumIsVariant (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand)
    (variant : Nat) : (stepInst c I env st (.enumIsVariant a variant)).Ext st := by
  ext_inst

theorem stepInst_ext_enumAssertVariant (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand)
    (variant : Nat) : (stepInst c I env st (.enumAssertVariant a variant)).Ext st := by
  ext_inst

theorem stepInst_ext_enumGetTag (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (name : String)
    (obj : Operand) : (stepInst c I env st (.enumGetTag name obj)).Ext st := by
  ext_inst

theorem stepInst_ext_enumAssertVariantRef (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State)
    (name : String) (obj : Operand) (variant : Nat) :
    (stepInst c I env st (.enumAssertVariantRef name obj variant)).Ext st := by
  ext_inst

theorem stepInst_ext_enumProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (name : String)
    (obj : Operand) (variant idx : Nat) : (stepInst c I env st (.enumProj name obj variant idx)).Ext st := by
  ext_inst

theorem stepInst_ext_enumExtract (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand)
    (variant idx : Nat) : (stepInst c I env st (.enumExtract a variant idx)).Ext st := by
  ext_inst

theorem stepInst_ext_divOvf (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (dop : DivOvfOp) (a b : Operand) :
    (stepInst c I env st (.divOvf dop a b)).Ext st := by
  ext_inst

theorem stepInst_ext_bswap (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.bswap a)).Ext st := by
  ext_inst

theorem stepInst_ext_objAlloc (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) :
    (stepInst c I env st (.objAlloc ty)).Ext st := by
  ext_inst

theorem stepInst_ext_objProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.objProj baseTy base idxs)).Ext st := by
  ext_inst

theorem stepInst_ext_objIndex (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base idx : Operand) :
    (stepInst c I env st (.objIndex baseTy base idx)).Ext st := by
  ext_inst

theorem stepInst_ext_objLoad (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (obj : Operand) :
    (stepInst c I env st (.objLoad ty obj)).Ext st := by
  ext_inst

theorem stepInst_ext_objStore (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (obj val : Operand) :
    (stepInst c I env st (.objStore ty obj val)).Ext st := by
  ext_inst

theorem stepInst_ext_objStoreV (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (obj val : Operand) :
    (stepInst c I env st (.objStoreV ty obj val)).Ext st := by
  ext_inst

theorem stepInst_ext_objMaterializeStack (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (obj : Operand) :
    (stepInst c I env st (.objMaterializeStack ty obj)).Ext st := by
  ext_inst

theorem stepInst_ext_constRef (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (g : String) :
    (stepInst c I env st (.constRef ty g)).Ext st := by
  ext_inst

theorem stepInst_ext_constProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.constProj baseTy base idxs)).Ext st := by
  ext_inst

theorem stepInst_ext_constIndex (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base idx : Operand) :
    (stepInst c I env st (.constIndex baseTy base idx)).Ext st := by
  ext_inst

theorem stepInst_ext_constLoad (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (ref : Operand) :
    (stepInst c I env st (.constLoad ty ref)).Ext st := by
  ext_inst

theorem stepInst_ext (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (i : HInst) :
    (stepInst c I env st i).Ext st := by
  match i with
  | .base i =>
    match i with
    | .bin .. => exact stepInst_ext_bin c I env st _ _ _
    | .cmp .. => exact stepInst_ext_cmp c I env st _ _ _
    | .isZero .. => exact stepInst_ext_isZero c I env st _
    | .not .. => exact stepInst_ext_not c I env st _
    | .neg .. => exact stepInst_ext_neg c I env st _
    | .clz .. => exact stepInst_ext_clz c I env st _
    | .ctz .. => exact stepInst_ext_ctz c I env st _
    | .ovf .. => exact stepInst_ext_ovf c I env st _ _ _
    | .sat .. => exact stepInst_ext_sat c I env st _ _ _ _
    | .cast .. => exact stepInst_ext_cast c I env st _ _ _
    | .select .. => exact stepInst_ext_select c I env st _ _ _
    | .evm .. => exact stepInst_ext_evm c I env st _ _
    | .mload .. => exact stepInst_ext_mload c I env st _ _
    | .mstore .. => exact stepInst_ext_mstore c I env st _ _ _
    | .memzero .. => exact stepInst_ext_memzero c I env st _ _
    | .malloc .. => exact stepInst_ext_malloc c I env st _
    | .alloca .. => exact stepInst_ext_alloca c I env st _
    | .symAddr .. => exact stepInst_ext_symAddr c I env st _
    | .symSize .. => exact stepInst_ext_symSize c I env st _
    | .funcPtr .. => exact stepInst_ext_funcPtr c I env st _
    | .blackBox .. => exact stepInst_ext_blackBox c I env st _
    | .insertValue .. => exact stepInst_ext_insertValue c I env st _ _ _
    | .extractValue .. => exact stepInst_ext_extractValue c I env st _ _
    | .keccakWords .. => exact stepInst_ext_keccakWords c I env st _
    | .call .. => exact stepInst_ext_call c I env st _ _
  | .gep .. => exact stepInst_ext_gep c I env st _ _ _
  | .mloadBytes .. => exact stepInst_ext_mloadBytes c I env st _ _
  | .truncNuw .. => exact stepInst_ext_truncNuw c I env st _ _
  | .aggMake .. => exact stepInst_ext_aggMake c I env st _ _
  | .extractConst .. => exact stepInst_ext_extractConst c I env st _ _
  | .enumMake .. => exact stepInst_ext_enumMake c I env st _ _ _
  | .enumTag .. => exact stepInst_ext_enumTag c I env st _
  | .enumIsVariant .. => exact stepInst_ext_enumIsVariant c I env st _ _
  | .enumAssertVariant .. => exact stepInst_ext_enumAssertVariant c I env st _ _
  | .enumExtract .. => exact stepInst_ext_enumExtract c I env st _ _ _
  | .enumGetTag .. => exact stepInst_ext_enumGetTag c I env st _ _
  | .enumAssertVariantRef .. => exact stepInst_ext_enumAssertVariantRef c I env st _ _ _
  | .enumProj .. => exact stepInst_ext_enumProj c I env st _ _ _ _
  | .divOvf .. => exact stepInst_ext_divOvf c I env st _ _ _
  | .bswap .. => exact stepInst_ext_bswap c I env st _
  | .objAlloc .. => exact stepInst_ext_objAlloc c I env st _
  | .objProj .. => exact stepInst_ext_objProj c I env st _ _ _
  | .objIndex .. => exact stepInst_ext_objIndex c I env st _ _ _
  | .objLoad .. => exact stepInst_ext_objLoad c I env st _ _
  | .objStore .. => exact stepInst_ext_objStore c I env st _ _ _
  | .objStoreV .. => exact stepInst_ext_objStoreV c I env st _ _ _
  | .objMaterializeStack .. => exact stepInst_ext_objMaterializeStack c I env st _ _
  | .constRef .. => exact stepInst_ext_constRef c I env st _ _
  | .constProj .. => exact stepInst_ext_constProj c I env st _ _ _
  | .constIndex .. => exact stepInst_ext_constIndex c I env st _ _ _
  | .constLoad .. => exact stepInst_ext_constLoad c I env st _ _

end Fe.Sonatina.H
