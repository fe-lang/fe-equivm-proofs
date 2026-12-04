import Fe.Sonatina.H.Sem
import Fe.Sonatina.H.MemoryFacts

/-!
# Only `obj.store` at a type that holds an enum writes poison

A cell of `MByte.poison` is the padding an enum object holds past its active variant's fields (R2,
`enumPad`).  `Val.cellsOf` is the one place a poison cell is made, and `objStoreV` the only
instruction that calls it.  A state with no poison cell (`State.PoisonFree`) reads as it read before
poison existed: `readBytes` and `load` give the bytes of the cells (`State.PoisonFree.readBytes`,
`State.PoisonFree.load`), and no instruction but `objStoreV` leaves a state with a poison cell
(`stepInst_pf`).  A terminator has no state in its result.  Allocation makes `byte` and `unw` cells
(`State.PoisonFree.alloc`, `State.PoisonFree.allocObj`).

The proof of `stepInst_pf` is `NoPanic.lean`'s: one line per constructor, `pf_inst`.
-/

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina

/-- A state with no poison cell. -/
def State.PoisonFree (st : State) : Prop := ∀ blk ∈ st.blocks, ∀ c ∈ blk.bytes, c ≠ MByte.poison

namespace State.PoisonFree

theorem foldl_set (o : Nat) : ∀ (L : List (MByte × Nat)) (A : Array MByte), (∀ c ∈ A, c ≠ .poison) →
    (∀ x ∈ L, x.1 ≠ .poison) →
    ∀ c ∈ L.foldl (fun a (x : MByte × Nat) => a.set! (o + x.2) x.1) A, c ≠ .poison
  | [], A, hA, _ => hA
  | x :: L, A, hA, hL => by
    simp only [List.foldl_cons]
    refine foldl_set o L _ (fun c hc => ?_) (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    rw [Array.set!_eq_setIfInBounds] at hc
    rcases Array.mem_or_eq_of_mem_setIfInBounds hc with h | rfl
    · exact hA c h
    · exact hL x (List.mem_cons_self ..)

theorem write {st : State} (h : st.PoisonFree) (r : Range) {cs : List MByte}
    (hcs : ∀ c ∈ cs, c ≠ .poison) : (st.write r cs).PoisonFree := by
  cases r with
  | empty => exact h
  | «at» b o =>
    intro blk hblk c hc
    simp only [State.write] at hblk
    obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp hblk
    simp only [Array.getElem?_modify] at hj
    split at hj
    · obtain ⟨blk0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hj
      exact foldl_set o _ _ (h blk0 (Array.mem_iff_getElem?.mpr ⟨_, hb0⟩)) (fun x hx =>
        hcs _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hx))) c hc
    · exact h blk (Array.mem_iff_getElem?.mpr ⟨_, hj⟩) c hc

theorem writeBytes {st : State} (h : st.PoisonFree) (r : Range) (bs : ByteArray) :
    (st.writeBytes r bs).PoisonFree := h.write r (map_byte_ne_poison _)

theorem alloc {st : State} (h : st.PoisonFree) (kind : BlockKind) (n a : Nat) (fresh : List UInt8) :
    (st.alloc kind n a fresh).PoisonFree := by
  intro blk hblk c hc
  simp only [State.alloc, Array.mem_push] at hblk
  rcases hblk with hb | rfl
  · exact h blk hb c hc
  · simp only [List.mem_toArray, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    simp

theorem heapReq {st : State} (h : st.PoisonFree) (n : Nat) :
    ({ st with heapReq := n } : State).PoisonFree := h

theorem allocObj {st : State} (h : st.PoisonFree) (n a : Nat) (fresh : List UInt8) :
    (st.allocObj n a fresh).PoisonFree := by
  intro blk hblk c hc
  simp only [State.allocObj, Array.mem_push] at hblk
  rcases hblk with hb | rfl
  · exact h blk hb c hc
  · simp only [List.mem_toArray, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    simp

theorem cellsAt {st : State} (h : st.PoisonFree) (b o len : Nat) : ∀ c ∈ st.cellsAt b o len, c ≠ .poison := by
  intro c hc
  unfold State.cellsAt at hc
  split at hc
  · next blk hb =>
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    rw [Array.getD_eq_getD_getElem?]
    by_cases hi : o + i < blk.bytes.size
    · rw [Array.getElem?_eq_getElem hi, Option.getD_some]
      exact h blk (Array.mem_iff_getElem?.mpr ⟨b, hb⟩) _ (Array.getElem_mem hi)
    · rw [Array.getElem?_eq_none (by omega)]
      simp
  · simp at hc

theorem cells {st : State} (h : st.PoisonFree) (r : Range) (len : Nat) : ∀ c ∈ st.cells r len, c ≠ .poison := by
  cases r with
  | empty => intro c hc; simp [State.cells] at hc
  | «at» b o => exact h.cellsAt b o len

/-- The cells a copy writes hold no poison. -/
theorem write_copy {st : State} (h : st.PoisonFree) (rd rs : Range) (len : Nat) :
    (st.write rd ((st.cells rs len).map MByte.init)).PoisonFree := by
  refine h.write rd fun c hc => ?_
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact fun he => h.cells rs len c0 hc0 (MByte.init_poison_iff c0 |>.mp he)

theorem write_cells {st : State} (h : st.PoisonFree) (r : Range) (v : Val) :
    (st.write r v.cells).PoisonFree := h.write r (cells_ne_poison v)

/-- Cells without poison are read as their byte values. -/
theorem mapM_val?_valD (addr : Nat → Nat) :
    ∀ cs : List MByte, (∀ c ∈ cs, c ≠ .poison) →
      cs.mapM (fun c : MByte => c.val? addr) = some (cs.map (·.valD addr))
  | [], _ => rfl
  | c :: cs, hcs => by
    simp only [List.mapM_cons, List.map_cons, MByte.val?_eq_valD (hcs c (List.mem_cons_self ..)),
      Option.bind_some, mapM_val?_valD addr cs (fun d hd => hcs d (List.mem_cons_of_mem _ hd))]
    rfl

/-- A state with no poison cell reads as it read before poison: the byte values of the cells. -/
theorem readBytes {st : State} (h : st.PoisonFree) (r : Range) (len : Nat) :
    st.readBytes r len = some ⟨((st.cells r len).map (·.valD st.addrOf)).toArray⟩ := by
  simp only [State.readBytes, mapM_val?_valD _ _ (h.cells r len), Option.map_some]

/-- A state with no poison cell loads as it loaded before poison. -/
theorem load {st : State} (h : st.PoisonFree) (b o : Nat) (ty : Ty) :
    st.load b o ty =
      match fragsOf (st.cellsAt b o 32), ty with
      | some (b', o'), .ptr _ | some (b', o'), .objRef _ | some (b', o'), .int 256 =>
        if o' < 2 ^ 256 then some (.ptr b' o') else none
      | some _, .int _ => none
      | _, .int n =>
        if (uInt256OfByteArray ⟨((st.cellsAt b o 32).map (·.valD st.addrOf)).toArray⟩).toNat < 2 ^ n
        then some (.int n (uInt256OfByteArray ⟨((st.cellsAt b o 32).map (·.valD st.addrOf)).toArray⟩).toNat)
        else none
      | _, _ => some (.int 256 (uInt256OfByteArray ⟨((st.cellsAt b o 32).map (·.valD st.addrOf)).toArray⟩).toNat) := by
  unfold State.load
  simp only [mapM_val?_valD _ _ (h.cellsAt b o 32)]
  rfl

end State.PoisonFree

/-- An instruction's result is `ok` only at a state with no poison cell. -/
def IRes.PF : IRes → Prop
  | .ok _ st => st.PoisonFree
  | _ => True

theorem IRes.PF.of_ok {r : IRes} {vals : List Val} {st' : State} (h : r.PF) (hr : r = .ok vals st') :
    st'.PoisonFree := by
  subst hr
  exact h

theorem liftFe_pf {α : Type} (I : ExecutionEnv) (st : State) (m : FeM α) (k : α → State → IRes)
    (hk : ∀ a w, (k a { st with world := w }).PF) : (liftFe I st m k).PF := by
  unfold liftFe
  split
  · trivial
  · trivial
  · exact hk _ _

theorem callH_pf (I : ExecutionEnv) (st : State) (h : st.PoisonFree) (ar : Range) (al : Nat) (rr : Range)
    (rl : UInt256) (fe : ByteArray → FeM (UInt256 × ByteArray)) : (callH I st ar al rr rl fe).PF := by
  unfold callH
  split
  · trivial
  · refine liftFe_pf _ _ _ _ (fun a w => ?_)
    exact State.PoisonFree.writeBytes (st := { st with world := w }) h _ _

/-- The leaves of `pf_ires`: what closes a goal without splitting it. -/
macro "pf_leaf" : tactic => `(tactic| first
  | exact trivial
  | exact ‹State.PoisonFree _›
  | exact State.PoisonFree.writeBytes ‹State.PoisonFree _› _ _
  | exact State.PoisonFree.write_cells ‹State.PoisonFree _› _ _
  | exact State.PoisonFree.write_copy ‹State.PoisonFree _› _ _ _)

theorem evmH_pf (I : ExecutionEnv) (st : State) (h : st.PoisonFree) (op : EvmOp) (args : List Val) :
    (evmH I st op args).PF := by
  unfold evmH
  dsimp only
  repeat' first
    | pf_leaf
    | refine callH_pf _ _ h _ _ _ _ _
    | refine liftFe_pf _ _ _ _ (fun _ _ => ?_)
    | split

/-- Prove `(stepInst ..).PF`: split the matches and close each leaf. -/
macro "pf_ires" : tactic => `(tactic| repeat' first
  | exact evmH_pf _ _ ‹_› _ _
  | pf_leaf
  | refine callH_pf _ _ ‹_› _ _ _ _ _
  | refine liftFe_pf _ _ _ _ (fun _ _ => ?_)
  | split)

macro "pf_inst" : tactic => `(tactic| (unfold stepInst; dsimp only; pf_ires))

theorem stepInst_pf_bin (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (bop : BinOp) (a b : Operand) :
    (stepInst c I env st (.base (.bin bop a b))).PF := by
  pf_inst

theorem stepInst_pf_cmp (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (cop : CmpOp) (a b : Operand) :
    (stepInst c I env st (.base (.cmp cop a b))).PF := by
  pf_inst

theorem stepInst_pf_isZero (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand) :
    (stepInst c I env st (.base (.isZero a))).PF := by
  pf_inst

theorem stepInst_pf_not (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand) :
    (stepInst c I env st (.base (.not a))).PF := by
  pf_inst

theorem stepInst_pf_neg (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand) :
    (stepInst c I env st (.base (.neg a))).PF := by
  pf_inst

theorem stepInst_pf_clz (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand) :
    (stepInst c I env st (.base (.clz a))).PF := by
  pf_inst

theorem stepInst_pf_ctz (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand) :
    (stepInst c I env st (.base (.ctz a))).PF := by
  pf_inst

theorem stepInst_pf_ovf (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (oop : OvfOp) (a b : Operand) :
    (stepInst c I env st (.base (.ovf oop a b))).PF := by
  pf_inst

theorem stepInst_pf_sat (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (sop : SatOp) (a b : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.sat sop a b ty))).PF := by
  pf_inst

theorem stepInst_pf_cast (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (cop : CastOp) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.cast cop a ty))).PF := by
  pf_inst

theorem stepInst_pf_select (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (cnd a b : Operand) :
    (stepInst c I env st (.base (.select cnd a b))).PF := by
  pf_inst

theorem stepInst_pf_evm (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (eop : EvmOp) (args : List Operand) :
    (stepInst c I env st (.base (.evm eop args))).PF := by
  pf_inst

theorem stepInst_pf_mload (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.mload a ty))).PF := by
  pf_inst

theorem stepInst_pf_mstore (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a v : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.mstore a v ty))).PF := by
  pf_inst

theorem stepInst_pf_memzero (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (d l : Operand) :
    (stepInst c I env st (.base (.memzero d l))).PF := by
  pf_inst

theorem stepInst_pf_malloc (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand) :
    (stepInst c I env st (.base (.malloc a))).PF := by
  pf_inst

theorem stepInst_pf_alloca (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (ty : Ty) :
    (stepInst c I env st (.base (.alloca ty))).PF := by
  pf_inst

theorem stepInst_pf_symAddr (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (s : String) :
    (stepInst c I env st (.base (.symAddr s))).PF := by
  pf_inst

theorem stepInst_pf_symSize (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (s : String) :
    (stepInst c I env st (.base (.symSize s))).PF := by
  pf_inst

theorem stepInst_pf_funcPtr (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (f : String) :
    (stepInst c I env st (.base (.funcPtr f))).PF := by
  pf_inst

theorem stepInst_pf_blackBox (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand) :
    (stepInst c I env st (.base (.blackBox a))).PF := by
  pf_inst

theorem stepInst_pf_insertValue (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a b d : Operand) :
    (stepInst c I env st (.base (.insertValue a b d))).PF := by
  pf_inst

theorem stepInst_pf_extractValue (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a b : Operand) :
    (stepInst c I env st (.base (.extractValue a b))).PF := by
  pf_inst

theorem stepInst_pf_keccakWords (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (ws : List Operand) :
    (stepInst c I env st (.base (.keccakWords ws))).PF := by
  pf_inst

theorem stepInst_pf_call (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (g : String) (args : List Operand) :
    (stepInst c I env st (.base (.call g args))).PF := by
  pf_inst

theorem stepInst_pf_gep (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.gep baseTy base idxs)).PF := by
  pf_inst

theorem stepInst_pf_mloadBytes (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a l : Operand) :
    (stepInst c I env st (.mloadBytes a l)).PF := by
  pf_inst

theorem stepInst_pf_truncNuw (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.truncNuw a ty)).PF := by
  pf_inst

theorem stepInst_pf_aggMake (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (ty : Ty) (args : List AggArg) :
    (stepInst c I env st (.aggMake ty args)).PF := by
  pf_inst

theorem stepInst_pf_extractConst (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand) (idx : Nat) :
    (stepInst c I env st (.extractConst a idx)).PF := by
  pf_inst

theorem stepInst_pf_enumMake (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (name : String)
    (variant : Nat) (args : List AggArg) :
    (stepInst c I env st (.enumMake name variant args)).PF := by
  pf_inst

theorem stepInst_pf_enumTag (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand) :
    (stepInst c I env st (.enumTag a)).PF := by
  pf_inst

theorem stepInst_pf_enumIsVariant (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand)
    (variant : Nat) : (stepInst c I env st (.enumIsVariant a variant)).PF := by
  pf_inst

theorem stepInst_pf_enumAssertVariant (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand)
    (variant : Nat) : (stepInst c I env st (.enumAssertVariant a variant)).PF := by
  pf_inst

theorem stepInst_pf_enumGetTag (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (name : String)
    (obj : Operand) : (stepInst c I env st (.enumGetTag name obj)).PF := by
  pf_inst

theorem stepInst_pf_enumAssertVariantRef (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree)
    (name : String) (obj : Operand) (variant : Nat) :
    (stepInst c I env st (.enumAssertVariantRef name obj variant)).PF := by
  pf_inst

theorem stepInst_pf_enumProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (name : String)
    (obj : Operand) (variant idx : Nat) : (stepInst c I env st (.enumProj name obj variant idx)).PF := by
  pf_inst

theorem stepInst_pf_enumExtract (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand)
    (variant idx : Nat) : (stepInst c I env st (.enumExtract a variant idx)).PF := by
  pf_inst

theorem stepInst_pf_divOvf (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (dop : DivOvfOp) (a b : Operand) :
    (stepInst c I env st (.divOvf dop a b)).PF := by
  pf_inst

theorem stepInst_pf_bswap (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (a : Operand) :
    (stepInst c I env st (.bswap a)).PF := by
  pf_inst

theorem stepInst_pf_objAlloc (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (ty : Ty) :
    (stepInst c I env st (.objAlloc ty)).PF := by
  pf_inst

theorem stepInst_pf_objProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.objProj baseTy base idxs)).PF := by
  pf_inst

theorem stepInst_pf_objIndex (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (baseTy : Ty) (base idx : Operand) :
    (stepInst c I env st (.objIndex baseTy base idx)).PF := by
  pf_inst

theorem stepInst_pf_objLoad (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (ty : Ty) (obj : Operand) :
    (stepInst c I env st (.objLoad ty obj)).PF := by
  pf_inst

theorem stepInst_pf_objStore (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (ty : Ty) (obj val : Operand) :
    (stepInst c I env st (.objStore ty obj val)).PF := by
  pf_inst

theorem stepInst_pf_objMaterializeStack (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (ty : Ty) (obj : Operand) :
    (stepInst c I env st (.objMaterializeStack ty obj)).PF := by
  pf_inst

theorem stepInst_pf_constRef (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (ty : Ty) (g : String) :
    (stepInst c I env st (.constRef ty g)).PF := by
  pf_inst

theorem stepInst_pf_constProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.constProj baseTy base idxs)).PF := by
  pf_inst

theorem stepInst_pf_constIndex (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (baseTy : Ty) (base idx : Operand) :
    (stepInst c I env st (.constIndex baseTy base idx)).PF := by
  pf_inst

theorem stepInst_pf_constLoad (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (ty : Ty) (ref : Operand) :
    (stepInst c I env st (.constLoad ty ref)).PF := by
  pf_inst

theorem stepInst_pf (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.PoisonFree) (i : HInst)
    (hv : ∀ ty o v, i ≠ .objStoreV ty o v) : (stepInst c I env st i).PF := by
  match i with
  | .base i =>
    match i with
    | .bin .. => exact stepInst_pf_bin c I env st h _ _ _
    | .cmp .. => exact stepInst_pf_cmp c I env st h _ _ _
    | .isZero .. => exact stepInst_pf_isZero c I env st h _
    | .not .. => exact stepInst_pf_not c I env st h _
    | .neg .. => exact stepInst_pf_neg c I env st h _
    | .clz .. => exact stepInst_pf_clz c I env st h _
    | .ctz .. => exact stepInst_pf_ctz c I env st h _
    | .ovf .. => exact stepInst_pf_ovf c I env st h _ _ _
    | .sat .. => exact stepInst_pf_sat c I env st h _ _ _ _
    | .cast .. => exact stepInst_pf_cast c I env st h _ _ _
    | .select .. => exact stepInst_pf_select c I env st h _ _ _
    | .evm .. => exact stepInst_pf_evm c I env st h _ _
    | .mload .. => exact stepInst_pf_mload c I env st h _ _
    | .mstore .. => exact stepInst_pf_mstore c I env st h _ _ _
    | .memzero .. => exact stepInst_pf_memzero c I env st h _ _
    | .malloc .. => exact stepInst_pf_malloc c I env st h _
    | .alloca .. => exact stepInst_pf_alloca c I env st h _
    | .symAddr .. => exact stepInst_pf_symAddr c I env st h _
    | .symSize .. => exact stepInst_pf_symSize c I env st h _
    | .funcPtr .. => exact stepInst_pf_funcPtr c I env st h _
    | .blackBox .. => exact stepInst_pf_blackBox c I env st h _
    | .insertValue .. => exact stepInst_pf_insertValue c I env st h _ _ _
    | .extractValue .. => exact stepInst_pf_extractValue c I env st h _ _
    | .keccakWords .. => exact stepInst_pf_keccakWords c I env st h _
    | .call .. => exact stepInst_pf_call c I env st h _ _
  | .gep .. => exact stepInst_pf_gep c I env st h _ _ _
  | .mloadBytes .. => exact stepInst_pf_mloadBytes c I env st h _ _
  | .truncNuw .. => exact stepInst_pf_truncNuw c I env st h _ _
  | .aggMake .. => exact stepInst_pf_aggMake c I env st h _ _
  | .extractConst .. => exact stepInst_pf_extractConst c I env st h _ _
  | .enumMake .. => exact stepInst_pf_enumMake c I env st h _ _ _
  | .enumTag .. => exact stepInst_pf_enumTag c I env st h _
  | .enumIsVariant .. => exact stepInst_pf_enumIsVariant c I env st h _ _
  | .enumAssertVariant .. => exact stepInst_pf_enumAssertVariant c I env st h _ _
  | .enumExtract .. => exact stepInst_pf_enumExtract c I env st h _ _ _
  | .enumGetTag .. => exact stepInst_pf_enumGetTag c I env st h _ _
  | .enumAssertVariantRef .. => exact stepInst_pf_enumAssertVariantRef c I env st h _ _ _
  | .enumProj .. => exact stepInst_pf_enumProj c I env st h _ _ _ _
  | .divOvf .. => exact stepInst_pf_divOvf c I env st h _ _ _
  | .bswap .. => exact stepInst_pf_bswap c I env st h _
  | .objAlloc .. => exact stepInst_pf_objAlloc c I env st h _
  | .objProj .. => exact stepInst_pf_objProj c I env st h _ _ _
  | .objIndex .. => exact stepInst_pf_objIndex c I env st h _ _ _
  | .objLoad .. => exact stepInst_pf_objLoad c I env st h _ _
  | .objStore .. => exact stepInst_pf_objStore c I env st h _ _ _
  | .objStoreV .. => exact absurd rfl (hv _ _ _)
  | .objMaterializeStack .. => exact stepInst_pf_objMaterializeStack c I env st h _ _
  | .constRef .. => exact stepInst_pf_constRef c I env st h _ _
  | .constProj .. => exact stepInst_pf_constProj c I env st h _ _ _
  | .constIndex .. => exact stepInst_pf_constIndex c I env st h _ _ _
  | .constLoad .. => exact stepInst_pf_constLoad c I env st h _ _


/-! ## Runs

A run of a section none of whose functions has an `objStoreV` keeps the state poison-free, from the
state `State.init w` that every run starts in: the induction below takes each node's state to be
poison-free, so every step of such a run reads as it read before poison (`State.PoisonFree.readBytes`,
`State.PoisonFree.load`). -/

/-- A function none of whose statements is an `obj.store` at a type that holds an enum. -/
def HFunc.NoStoreV (f : HFunc) : Prop :=
  ∀ b ∈ f.blocks, ∀ s ∈ b.body, ∀ ty o v, s.inst ≠ .objStoreV ty o v

/-- A section none of whose functions has one. -/
def HSection.NoStoreV (P : HSection) : Prop := ∀ f ∈ P.module.funcs, f.NoStoreV

theorem State.PoisonFree.init (w : World) : (State.init w).PoisonFree := fun blk hb => by
  simp [State.init] at hb

/-- A run of statements goes on, or ends, in a state with no poison cell. -/
def BOut.PF : BOut → Prop
  | .cont _ st => st.PoisonFree
  | .halt _ => True

/-- A run of a function returns in a state with no poison cell, or halts. -/
def FOut.PF : FOut → Prop
  | .ret _ st => st.PoisonFree
  | .halt _ => True

mutual

theorem ExecBody.pf {P : HSection} {I : ExecutionEnv} {env : HEnv} {ss : List HStmt} {st : State}
    {o : BOut} (hP : P.NoStoreV) (hss : ∀ s ∈ ss, ∀ ty o v, s.inst ≠ .objStoreV ty o v)
    (hst : st.PoisonFree) (h : ExecBody P I env ss st o) : o.PF :=
  match h with
  | .nil => hst
  | .step hi _ hr =>
    ExecBody.pf hP (fun s hs => hss s (List.mem_cons_of_mem _ hs))
      (IRes.PF.of_ok (stepInst_pf P.ctx I _ st hst _ (hss _ (List.mem_cons_self ..))) hi) hr
  | .exit _ => trivial
  | .ub _ => trivial
  | .alloca _ _ _ _ _ hr =>
    ExecBody.pf hP (fun s hs => hss s (List.mem_cons_of_mem _ hs)) (hst.alloc _ _ _ _) hr
  | .objAlloc _ _ _ _ _ hr =>
    ExecBody.pf hP (fun s hs => hss s (List.mem_cons_of_mem _ hs)) (hst.allocObj _ _ _) hr
  | .malloc _ _ _ _ _ _ _ hr =>
    ExecBody.pf hP (fun s hs => hss s (List.mem_cons_of_mem _ hs))
      ((hst.alloc _ _ _ _).heapReq _) hr
  | .exhausted .. => trivial
  | .call _ _ hc _ hr =>
    ExecBody.pf hP (fun s hs => hss s (List.mem_cons_of_mem _ hs)) (ExecFunc.pf hP hst hc) hr
  | .callHalt .. => trivial

theorem ExecBlocks.pf {P : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {prev : Option Nat}
    {id : Nat} {st : State} {o : FOut} (hP : P.NoStoreV) (hf : f.NoStoreV) (hst : st.PoisonFree)
    (h : ExecBlocks P I f env prev id st o) : o.PF :=
  match h with
  | .goto hb _ hbody _ hr =>
    ExecBlocks.pf hP hf
      (ExecBody.pf hP (hf _ (List.mem_of_find?_eq_some hb)) hst hbody) hr
  | .ret hb _ hbody _ => ExecBody.pf hP (hf _ (List.mem_of_find?_eq_some hb)) hst hbody
  | .halt .. => trivial
  | .bodyHalt .. => trivial

theorem ExecFunc.pf {P : HSection} {I : ExecutionEnv} {name : String} {args : List Val}
    {st : State} {o : FOut} (hP : P.NoStoreV) (hst : st.PoisonFree) (h : ExecFunc P I name args st o) :
    o.PF :=
  match h with
  | .mk hf _ _ hr => ExecBlocks.pf hP (hP _ (List.mem_of_find?_eq_some hf)) hst hr

end

end Fe.Sonatina.H
