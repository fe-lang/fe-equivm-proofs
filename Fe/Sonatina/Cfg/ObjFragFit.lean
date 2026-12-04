import Fe.Sonatina.H.PoisonFree
import Fe.Sonatina.Cfg.AggFactsV

/-!
# No pointer fragment past a word in the memory of a run (`s3/enumtier`, step 2)

`State.load` of `i256` or a pointer is `none` (`ub`) on the 32 fragments of a pointer whose offset is `>= 2 ^ 256`.  A typed
store writes only pointers that fit (`Val.fits`, `Val.fitsIn`), so no run reaches such fragments: `State.FragFit st` says
every cell of every block is no such fragment (`MByte.Fit`), `stepInst_ff` that every instruction but `objStoreV` keeps it,
and `ExecBody.ff` that a run of a section with no `objStoreV` keeps it.

The one instruction that writes the cells of a value it was not checked against is `evm_mstore`, which writes `v.cells` of any
scalar operand: a step keeps `FragFit` if the values of the environment have fitting cells (`EnvFit`), which the values `bindVals`
binds have (they fit their declared types), so a run keeps both.

A copy of `H/PoisonFree.lean`'s structure.  It is a fact of H, not of `obj_lower`.
-/

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina

/-- The cell is not a fragment of a pointer whose offset does not fit a word. -/
def MByte.Fit : MByte → Prop
  | .frag _ o _ => o < 2 ^ 256
  | _ => True

/-- A state none of whose cells is a fragment of a pointer that does not fit a word. -/
def State.FragFit (st : State) : Prop := ∀ blk ∈ st.blocks, ∀ c ∈ blk.bytes, c.Fit

/-- The cells of the values of the environment fit. -/
def EnvFit (env : HEnv) : Prop := ∀ (x : Nat) (v : Val), env[x]? = some v → ∀ c ∈ v.cells, c.Fit

theorem MByte.Fit.init {c : MByte} (h : c.Fit) : c.init.Fit := by
  cases c <;> simp_all [MByte.init, MByte.Fit]

theorem byte_fit (l : List UInt8) : ∀ c ∈ l.map MByte.byte, c.Fit := by
  intro c hc
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
  trivial

/-! ## The cells of a value that fits a type fit -/

theorem Val.fitsIn_agg_inv {structs : List (String × List Ty)} {fs : List Val} {ty : Ty}
    (h : (Val.agg fs).fitsIn structs ty = true) :
    (∃ tys, Val.fitsEach structs fs tys = true) ∨
      ∃ tb t fs' tys, fs = [.int tb t, .agg fs'] ∧ Val.fitsEach structs fs' tys = true := by
  by_cases he : ∃ n, ty = .enum n
  · obtain ⟨n, rfl⟩ := he
    obtain ⟨tb, vs, t, fs', tys, -, -, -, hv, -, hf⟩ := Val.fitsIn_enum_inv h
    exact Or.inr ⟨tb, t, fs', tys, Val.agg.inj hv, hf⟩
  · rw [Val.fitsIn_agg_of_ne_enum fun n hn => he ⟨n, hn⟩] at h
    cases hf : ty.fieldTys structs with
    | none => simp [hf] at h
    | some tys => simp only [hf] at h; exact Or.inl ⟨tys, h⟩

mutual
theorem Val.cells_fit_of_fitsIn (structs : List (String × List Ty)) :
    ∀ (v : Val) (ty : Ty), v.fitsIn structs ty = true → ∀ c ∈ v.cells, c.Fit
  | .int _ _, _, _ => by
    intro c hc
    simp only [Val.cells, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial
  | .ptr b o, ty, h => by
    intro c hc
    simp only [Val.cells, List.mem_map] at hc
    obtain ⟨i, _, rfl⟩ := hc
    cases ty <;> simp [Val.fitsIn] at h <;> first | exact h | exact h.2
  | .agg fs, ty, h => by
    rcases Val.fitsIn_agg_inv h with ⟨tys, hf⟩ | ⟨tb, t, fs', tys, rfl, hf⟩
    · simpa [Val.cells] using Val.cellsAll_fit_of_fitsEach structs fs tys hf
    · intro c hc
      have := Val.cellsAll_fit_of_fitsEach structs fs' tys hf
      simp only [Val.cells, Val.cellsAll, List.mem_append, List.append_nil, List.mem_map] at hc this ⊢
      rcases hc with ⟨_, _, rfl⟩ | hc
      · trivial
      · exact this c hc
  | .cref .., _, _ => by intro c hc; simp [Val.cells] at hc

theorem Val.cellsAll_fit_of_fitsEach (structs : List (String × List Ty)) :
    ∀ (fs : List Val) (tys : List Ty), Val.fitsEach structs fs tys = true → ∀ c ∈ Val.cellsAll fs, c.Fit
  | [], [], _ => by simp [Val.cellsAll]
  | [], _ :: _, h => by simp [Val.fitsEach] at h
  | _ :: _, [], h => by simp [Val.fitsEach] at h
  | v :: fs, t :: tys, h => by
    simp only [Val.fitsEach, Bool.and_eq_true] at h
    intro c hc
    simp only [Val.cellsAll, List.mem_append] at hc
    rcases hc with hc | hc
    · exact Val.cells_fit_of_fitsIn structs v t h.1 c hc
    · exact Val.cellsAll_fit_of_fitsEach structs fs tys h.2 c hc
end

theorem Val.cells_fit_of_fits {v : Val} {ty : Ty} (h : v.fits ty = true) : ∀ c ∈ v.cells, c.Fit :=
  Val.cells_fit_of_fitsIn [] v ty (Val.fitsIn_of_fits h)

/-! ## The state -/

namespace State.FragFit

theorem foldl_set (o : Nat) : ∀ (L : List (MByte × Nat)) (A : Array MByte), (∀ c ∈ A, c.Fit) →
    (∀ x ∈ L, x.1.Fit) → ∀ c ∈ L.foldl (fun a (x : MByte × Nat) => a.set! (o + x.2) x.1) A, c.Fit
  | [], A, hA, _ => hA
  | x :: L, A, hA, hL => by
    simp only [List.foldl_cons]
    refine foldl_set o L _ (fun c hc => ?_) (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    rw [Array.set!_eq_setIfInBounds] at hc
    rcases Array.mem_or_eq_of_mem_setIfInBounds hc with h | rfl
    · exact hA c h
    · exact hL x (List.mem_cons_self ..)

theorem write {st : State} (h : st.FragFit) (r : Range) {cs : List MByte} (hcs : ∀ c ∈ cs, c.Fit) :
    (st.write r cs).FragFit := by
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

theorem writeBytes {st : State} (h : st.FragFit) (r : Range) (bs : ByteArray) : (st.writeBytes r bs).FragFit :=
  h.write r (byte_fit _)

theorem alloc {st : State} (h : st.FragFit) (kind : BlockKind) (n a : Nat) (fresh : List UInt8) :
    (st.alloc kind n a fresh).FragFit := by
  intro blk hblk c hc
  simp only [State.alloc, Array.mem_push] at hblk
  rcases hblk with hb | rfl
  · exact h blk hb c hc
  · simp only [List.mem_toArray, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial

theorem heapReq {st : State} (h : st.FragFit) (n : Nat) : ({ st with heapReq := n } : State).FragFit := h

theorem allocObj {st : State} (h : st.FragFit) (n a : Nat) (fresh : List UInt8) : (st.allocObj n a fresh).FragFit := by
  intro blk hblk c hc
  simp only [State.allocObj, Array.mem_push] at hblk
  rcases hblk with hb | rfl
  · exact h blk hb c hc
  · simp only [List.mem_toArray, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial

theorem cellsAt {st : State} (h : st.FragFit) (b o len : Nat) : ∀ c ∈ st.cellsAt b o len, c.Fit := by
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
      simp [MByte.Fit]
  · simp at hc

theorem cells {st : State} (h : st.FragFit) (r : Range) (len : Nat) : ∀ c ∈ st.cells r len, c.Fit := by
  cases r with
  | empty => intro c hc; simp [State.cells] at hc
  | «at» b o => exact h.cellsAt b o len

theorem write_copy {st : State} (h : st.FragFit) (rd rs : Range) (len : Nat) :
    (st.write rd ((st.cells rs len).map MByte.init)).FragFit := by
  refine h.write rd fun c hc => ?_
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact (h.cells rs len c0 hc0).init

/-- A store of a value that fits the scalar type. -/
theorem write_fits {st : State} (h : st.FragFit) (r : Range) (y : Val) (ty : Ty)
    (hy : (Ty.value ty && y.fits ty) = true) : (st.write r y.cells).FragFit :=
  h.write r (Val.cells_fit_of_fits ((Bool.and_eq_true _ _).mp hy).2)

/-- A store of a value that fits a type of raw memory that is no scalar. -/
theorem write_fitsIn₁ {st : State} (h : st.FragFit) (r : Range) (y : Val) (structs : List (String × List Ty))
    (ty : Ty) (fuel : Nat) (hy : (!Ty.value ty && Ty.hType structs fuel ty && y.fitsIn structs ty) = true) :
    (st.write r y.cells).FragFit :=
  h.write r (Val.cells_fit_of_fitsIn structs y ty ((Bool.and_eq_true _ _).mp hy).2)

/-- A store of a value that fits a type of raw memory. -/
theorem write_fitsIn₂ {st : State} (h : st.FragFit) (r : Range) (y : Val) (structs : List (String × List Ty))
    (ty : Ty) (fuel : Nat) (hy : (Ty.hType structs fuel ty && y.fitsIn structs ty) = true) :
    (st.write r y.cells).FragFit :=
  h.write r (Val.cells_fit_of_fitsIn structs y ty ((Bool.and_eq_true _ _).mp hy).2)

end State.FragFit

theorem State.FragFit.init (w : World) : (State.init w).FragFit := fun blk hb => by
  simp [State.init] at hb

/-- The values an operand list evaluates to have fitting cells in a fitting environment. -/
theorem EnvFit.evalOp {env : HEnv} (he : EnvFit env) {o : Operand} {v : Val} (h : H.evalOp env o = some v) :
    ∀ c ∈ v.cells, c.Fit := by
  cases o with
  | var x => exact he x v h
  | imm bits value =>
    simp only [H.evalOp, Option.some.injEq] at h
    subst h
    intro c hc
    simp only [Val.cells, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial

theorem EnvFit.mapM_evalOp {env : HEnv} (he : EnvFit env) {args : List Operand} {vs : List Val}
    (h : args.mapM (H.evalOp env) = some vs) : ∀ v ∈ vs, ∀ c ∈ v.cells, c.Fit := by
  induction args generalizing vs with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp
  | cons a args ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact he.evalOp hv
    · exact ih hvs w hw


/-- An instruction's result is `ok` only at a state with no out-of-range fragment. -/
def IRes.FF : IRes → Prop
  | .ok _ st => st.FragFit
  | _ => True

theorem IRes.FF.of_ok {r : IRes} {vals : List Val} {st' : State} (h : r.FF) (hr : r = .ok vals st') :
    st'.FragFit := by
  subst hr
  exact h

theorem liftFe_ff {α : Type} (I : ExecutionEnv) (st : State) (m : FeM α) (k : α → State → IRes)
    (hk : ∀ a w, (k a { st with world := w }).FF) : (liftFe I st m k).FF := by
  unfold liftFe
  split
  · trivial
  · trivial
  · exact hk _ _

theorem callH_ff (I : ExecutionEnv) (st : State) (h : st.FragFit) (ar : Range) (al : Nat) (rr : Range)
    (rl : UInt256) (fe : ByteArray → FeM (UInt256 × ByteArray)) : (callH I st ar al rr rl fe).FF := by
  unfold callH
  split
  · trivial
  · refine liftFe_ff _ _ _ _ (fun a w => ?_)
    exact State.FragFit.writeBytes (st := { st with world := w }) h _ _

set_option hygiene false in
/-- The leaves of `ff_ires`: what closes a goal without splitting it. -/
macro "ff_leaf" : tactic => `(tactic| first
  | exact trivial
  | exact ‹State.FragFit _›
  | exact State.FragFit.writeBytes ‹State.FragFit _› _ _
  | exact State.FragFit.write_fits ‹State.FragFit _› _ _ _ ‹_›
  | exact State.FragFit.write_fitsIn₁ ‹State.FragFit _› _ _ _ _ _ ‹_›
  | exact State.FragFit.write_fitsIn₂ ‹State.FragFit _› _ _ _ _ _ ‹_›
  | exact State.FragFit.write_copy ‹State.FragFit _› _ _ _
  | exact State.FragFit.write ‹State.FragFit _› _ (hargs _ (by simp)))

theorem evmH_ff (I : ExecutionEnv) (st : State) (h : st.FragFit) (op : EvmOp) (args : List Val)
    (hargs : ∀ v ∈ args, ∀ c ∈ v.cells, c.Fit) : (evmH I st op args).FF := by
  unfold evmH
  dsimp only
  repeat' first
    | ff_leaf
    | refine callH_ff _ _ h _ _ _ _ _
    | refine liftFe_ff _ _ _ _ (fun _ _ => ?_)
    | split

/-- Prove `(stepInst ..).FF`: split the matches and close each leaf. -/
macro "ff_ires" : tactic => `(tactic| repeat' first
  | exact evmH_ff _ _ ‹State.FragFit _› _ _ (EnvFit.mapM_evalOp ‹EnvFit _› ‹List.mapM _ _ = some _›)
  | ff_leaf
  | refine callH_ff _ _ ‹_› _ _ _ _ _
  | refine liftFe_ff _ _ _ _ (fun _ _ => ?_)
  | split)

macro "ff_inst" : tactic => `(tactic| (unfold stepInst; dsimp only; ff_ires))

theorem stepInst_ff_bin (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (bop : BinOp) (a b : Operand) :
    (stepInst c I env st (.base (.bin bop a b))).FF := by
  ff_inst

theorem stepInst_ff_cmp (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (cop : CmpOp) (a b : Operand) :
    (stepInst c I env st (.base (.cmp cop a b))).FF := by
  ff_inst

theorem stepInst_ff_isZero (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand) :
    (stepInst c I env st (.base (.isZero a))).FF := by
  ff_inst

theorem stepInst_ff_not (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand) :
    (stepInst c I env st (.base (.not a))).FF := by
  ff_inst

theorem stepInst_ff_neg (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand) :
    (stepInst c I env st (.base (.neg a))).FF := by
  ff_inst

theorem stepInst_ff_clz (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand) :
    (stepInst c I env st (.base (.clz a))).FF := by
  ff_inst

theorem stepInst_ff_ctz (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand) :
    (stepInst c I env st (.base (.ctz a))).FF := by
  ff_inst

theorem stepInst_ff_ovf (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (oop : OvfOp) (a b : Operand) :
    (stepInst c I env st (.base (.ovf oop a b))).FF := by
  ff_inst

theorem stepInst_ff_sat (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (sop : SatOp) (a b : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.sat sop a b ty))).FF := by
  ff_inst

theorem stepInst_ff_cast (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (cop : CastOp) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.cast cop a ty))).FF := by
  ff_inst

theorem stepInst_ff_select (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (cnd a b : Operand) :
    (stepInst c I env st (.base (.select cnd a b))).FF := by
  ff_inst

theorem stepInst_ff_evm (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (eop : EvmOp) (args : List Operand) :
    (stepInst c I env st (.base (.evm eop args))).FF := by
  ff_inst

theorem stepInst_ff_mload (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.mload a ty))).FF := by
  ff_inst

theorem stepInst_ff_mstore (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a v : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.mstore a v ty))).FF := by
  ff_inst

theorem stepInst_ff_memzero (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (d l : Operand) :
    (stepInst c I env st (.base (.memzero d l))).FF := by
  ff_inst

theorem stepInst_ff_malloc (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand) :
    (stepInst c I env st (.base (.malloc a))).FF := by
  ff_inst

theorem stepInst_ff_alloca (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (ty : Ty) :
    (stepInst c I env st (.base (.alloca ty))).FF := by
  ff_inst

theorem stepInst_ff_symAddr (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (s : String) :
    (stepInst c I env st (.base (.symAddr s))).FF := by
  ff_inst

theorem stepInst_ff_symSize (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (s : String) :
    (stepInst c I env st (.base (.symSize s))).FF := by
  ff_inst

theorem stepInst_ff_funcPtr (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (f : String) :
    (stepInst c I env st (.base (.funcPtr f))).FF := by
  ff_inst

theorem stepInst_ff_blackBox (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand) :
    (stepInst c I env st (.base (.blackBox a))).FF := by
  ff_inst

theorem stepInst_ff_insertValue (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a b d : Operand) :
    (stepInst c I env st (.base (.insertValue a b d))).FF := by
  ff_inst

theorem stepInst_ff_extractValue (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a b : Operand) :
    (stepInst c I env st (.base (.extractValue a b))).FF := by
  ff_inst

theorem stepInst_ff_keccakWords (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (ws : List Operand) :
    (stepInst c I env st (.base (.keccakWords ws))).FF := by
  ff_inst

theorem stepInst_ff_call (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (g : String) (args : List Operand) :
    (stepInst c I env st (.base (.call g args))).FF := by
  ff_inst

theorem stepInst_ff_gep (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.gep baseTy base idxs)).FF := by
  ff_inst

theorem stepInst_ff_mloadBytes (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a l : Operand) :
    (stepInst c I env st (.mloadBytes a l)).FF := by
  ff_inst

theorem stepInst_ff_truncNuw (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.truncNuw a ty)).FF := by
  ff_inst

theorem stepInst_ff_aggMake (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (ty : Ty) (args : List AggArg) :
    (stepInst c I env st (.aggMake ty args)).FF := by
  ff_inst

theorem stepInst_ff_extractConst (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand) (idx : Nat) :
    (stepInst c I env st (.extractConst a idx)).FF := by
  ff_inst

theorem stepInst_ff_enumMake (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (name : String)
    (variant : Nat) (args : List AggArg) :
    (stepInst c I env st (.enumMake name variant args)).FF := by
  ff_inst

theorem stepInst_ff_enumTag (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand) :
    (stepInst c I env st (.enumTag a)).FF := by
  ff_inst

theorem stepInst_ff_enumIsVariant (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand)
    (variant : Nat) : (stepInst c I env st (.enumIsVariant a variant)).FF := by
  ff_inst

theorem stepInst_ff_enumAssertVariant (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand)
    (variant : Nat) : (stepInst c I env st (.enumAssertVariant a variant)).FF := by
  ff_inst

theorem stepInst_ff_enumGetTag (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (name : String)
    (obj : Operand) : (stepInst c I env st (.enumGetTag name obj)).FF := by
  ff_inst

theorem stepInst_ff_enumAssertVariantRef (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env)
    (name : String) (obj : Operand) (variant : Nat) :
    (stepInst c I env st (.enumAssertVariantRef name obj variant)).FF := by
  ff_inst

theorem stepInst_ff_enumProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (name : String)
    (obj : Operand) (variant idx : Nat) : (stepInst c I env st (.enumProj name obj variant idx)).FF := by
  ff_inst

theorem stepInst_ff_enumExtract (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand)
    (variant idx : Nat) : (stepInst c I env st (.enumExtract a variant idx)).FF := by
  ff_inst

theorem stepInst_ff_divOvf (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (dop : DivOvfOp) (a b : Operand) :
    (stepInst c I env st (.divOvf dop a b)).FF := by
  ff_inst

theorem stepInst_ff_bswap (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (a : Operand) :
    (stepInst c I env st (.bswap a)).FF := by
  ff_inst

theorem stepInst_ff_objAlloc (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (ty : Ty) :
    (stepInst c I env st (.objAlloc ty)).FF := by
  ff_inst

theorem stepInst_ff_objProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.objProj baseTy base idxs)).FF := by
  ff_inst

theorem stepInst_ff_objIndex (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (baseTy : Ty) (base idx : Operand) :
    (stepInst c I env st (.objIndex baseTy base idx)).FF := by
  ff_inst

theorem stepInst_ff_objLoad (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (ty : Ty) (obj : Operand) :
    (stepInst c I env st (.objLoad ty obj)).FF := by
  ff_inst

theorem stepInst_ff_objStore (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (ty : Ty) (obj val : Operand) :
    (stepInst c I env st (.objStore ty obj val)).FF := by
  ff_inst

theorem stepInst_ff_objMaterializeStack (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (ty : Ty) (obj : Operand) :
    (stepInst c I env st (.objMaterializeStack ty obj)).FF := by
  ff_inst

theorem stepInst_ff_constRef (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (ty : Ty) (g : String) :
    (stepInst c I env st (.constRef ty g)).FF := by
  ff_inst

theorem stepInst_ff_constProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.constProj baseTy base idxs)).FF := by
  ff_inst

theorem stepInst_ff_constIndex (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (baseTy : Ty) (base idx : Operand) :
    (stepInst c I env st (.constIndex baseTy base idx)).FF := by
  ff_inst

theorem stepInst_ff_constLoad (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (ty : Ty) (ref : Operand) :
    (stepInst c I env st (.constLoad ty ref)).FF := by
  ff_inst

theorem stepInst_ff (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (h : st.FragFit) (he : EnvFit env) (i : HInst)
    (hv : ∀ ty o v, i ≠ .objStoreV ty o v) : (stepInst c I env st i).FF := by
  match i with
  | .base i =>
    match i with
    | .bin .. => exact stepInst_ff_bin c I env st h he _ _ _
    | .cmp .. => exact stepInst_ff_cmp c I env st h he _ _ _
    | .isZero .. => exact stepInst_ff_isZero c I env st h he _
    | .not .. => exact stepInst_ff_not c I env st h he _
    | .neg .. => exact stepInst_ff_neg c I env st h he _
    | .clz .. => exact stepInst_ff_clz c I env st h he _
    | .ctz .. => exact stepInst_ff_ctz c I env st h he _
    | .ovf .. => exact stepInst_ff_ovf c I env st h he _ _ _
    | .sat .. => exact stepInst_ff_sat c I env st h he _ _ _ _
    | .cast .. => exact stepInst_ff_cast c I env st h he _ _ _
    | .select .. => exact stepInst_ff_select c I env st h he _ _ _
    | .evm .. => exact stepInst_ff_evm c I env st h he _ _
    | .mload .. => exact stepInst_ff_mload c I env st h he _ _
    | .mstore .. => exact stepInst_ff_mstore c I env st h he _ _ _
    | .memzero .. => exact stepInst_ff_memzero c I env st h he _ _
    | .malloc .. => exact stepInst_ff_malloc c I env st h he _
    | .alloca .. => exact stepInst_ff_alloca c I env st h he _
    | .symAddr .. => exact stepInst_ff_symAddr c I env st h he _
    | .symSize .. => exact stepInst_ff_symSize c I env st h he _
    | .funcPtr .. => exact stepInst_ff_funcPtr c I env st h he _
    | .blackBox .. => exact stepInst_ff_blackBox c I env st h he _
    | .insertValue .. => exact stepInst_ff_insertValue c I env st h he _ _ _
    | .extractValue .. => exact stepInst_ff_extractValue c I env st h he _ _
    | .keccakWords .. => exact stepInst_ff_keccakWords c I env st h he _
    | .call .. => exact stepInst_ff_call c I env st h he _ _
  | .gep .. => exact stepInst_ff_gep c I env st h he _ _ _
  | .mloadBytes .. => exact stepInst_ff_mloadBytes c I env st h he _ _
  | .truncNuw .. => exact stepInst_ff_truncNuw c I env st h he _ _
  | .aggMake .. => exact stepInst_ff_aggMake c I env st h he _ _
  | .extractConst .. => exact stepInst_ff_extractConst c I env st h he _ _
  | .enumMake .. => exact stepInst_ff_enumMake c I env st h he _ _ _
  | .enumTag .. => exact stepInst_ff_enumTag c I env st h he _
  | .enumIsVariant .. => exact stepInst_ff_enumIsVariant c I env st h he _ _
  | .enumAssertVariant .. => exact stepInst_ff_enumAssertVariant c I env st h he _ _
  | .enumExtract .. => exact stepInst_ff_enumExtract c I env st h he _ _ _
  | .enumGetTag .. => exact stepInst_ff_enumGetTag c I env st h he _ _
  | .enumAssertVariantRef .. => exact stepInst_ff_enumAssertVariantRef c I env st h he _ _ _
  | .enumProj .. => exact stepInst_ff_enumProj c I env st h he _ _ _ _
  | .divOvf .. => exact stepInst_ff_divOvf c I env st h he _ _ _
  | .bswap .. => exact stepInst_ff_bswap c I env st h he _
  | .objAlloc .. => exact stepInst_ff_objAlloc c I env st h he _
  | .objProj .. => exact stepInst_ff_objProj c I env st h he _ _ _
  | .objIndex .. => exact stepInst_ff_objIndex c I env st h he _ _ _
  | .objLoad .. => exact stepInst_ff_objLoad c I env st h he _ _
  | .objStore .. => exact stepInst_ff_objStore c I env st h he _ _ _
  | .objStoreV .. => exact absurd rfl (hv _ _ _)
  | .objMaterializeStack .. => exact stepInst_ff_objMaterializeStack c I env st h he _ _
  | .constRef .. => exact stepInst_ff_constRef c I env st h he _ _
  | .constProj .. => exact stepInst_ff_constProj c I env st h he _ _ _
  | .constIndex .. => exact stepInst_ff_constIndex c I env st h he _ _ _
  | .constLoad .. => exact stepInst_ff_constLoad c I env st h he _ _




theorem EnvFit.empty : EnvFit {} := fun x v h => by simp at h

theorem EnvFit.insert {env : HEnv} (he : EnvFit env) {k : Nat} {v : Val} (hv : ∀ c ∈ v.cells, c.Fit) :
    EnvFit (env.insert k v) := by
  intro x w hw
  rw [Std.TreeMap.getElem?_insert] at hw
  split at hw
  · obtain rfl := Option.some.inj hw; exact hv
  · exact he x w hw

theorem bindVals_envFit {structs : List (String × List Ty)} {env env' : HEnv} {dsts : List (Nat × Ty)}
    {vals : List Val} (h : bindVals structs env dsts vals = some env') (he : EnvFit env) : EnvFit env' := by
  unfold bindVals at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    have key : ∀ (l : List ((Nat × Ty) × Val)) (e : HEnv), EnvFit e →
        (∀ p ∈ l, p.2.fitsIn structs p.1.2 = true) →
        EnvFit (l.foldl (fun env (x : (Nat × Ty) × Val) => env.insert x.1.1 x.2) e) := by
      intro l
      induction l with
      | nil => intro e he _; exact he
      | cons p l ih =>
        intro e he hl
        exact ih _ (he.insert (Val.cells_fit_of_fitsIn structs p.2 p.1.2 (hl p (List.mem_cons_self ..))))
          fun q hq => hl q (List.mem_cons_of_mem _ hq)
    exact key _ env he fun p hp => hc.2 p hp
  · cases h

theorem enter_envFit {structs : List (String × List Ty)} {env env' : HEnv} {prev : Option Nat} {b : HBlock}
    (h : enter structs env prev b = some env') (he : EnvFit env) : EnvFit env' := by
  unfold enter at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vals, -, hb⟩ := h
  exact bindVals_envFit hb he

/-- A run of statements goes on, or ends, in an environment of fitting cells and a state with no out-of-range
    fragment. -/
def BOut.FF : BOut → Prop
  | .cont env st => EnvFit env ∧ st.FragFit
  | .halt _ => True

/-- A run of a function returns in a state with no out-of-range fragment, or halts. -/
def FOut.FF : FOut → Prop
  | .ret _ st => st.FragFit
  | .halt _ => True

mutual

theorem ExecBody.ff {P : HSection} {I : ExecutionEnv} {env : HEnv} {ss : List HStmt} {st : State}
    {o : BOut} (hP : P.NoStoreV) (hss : ∀ s ∈ ss, ∀ ty o v, s.inst ≠ .objStoreV ty o v)
    (hst : st.FragFit) (he : EnvFit env) (h : ExecBody P I env ss st o) : o.FF :=
  match h with
  | .nil => ⟨he, hst⟩
  | .step hi hb hr =>
    ExecBody.ff hP (fun s hs => hss s (List.mem_cons_of_mem _ hs))
      (IRes.FF.of_ok (stepInst_ff P.ctx I _ st hst he _ (hss _ (List.mem_cons_self ..))) hi)
      (bindVals_envFit hb he) hr
  | .exit _ => trivial
  | .ub _ => trivial
  | .alloca _ _ _ _ hb hr =>
    ExecBody.ff hP (fun s hs => hss s (List.mem_cons_of_mem _ hs)) (hst.alloc _ _ _ _) (bindVals_envFit hb he) hr
  | .objAlloc _ _ _ _ hb hr =>
    ExecBody.ff hP (fun s hs => hss s (List.mem_cons_of_mem _ hs)) (hst.allocObj _ _ _) (bindVals_envFit hb he) hr
  | .malloc _ _ _ _ _ _ hb hr =>
    ExecBody.ff hP (fun s hs => hss s (List.mem_cons_of_mem _ hs))
      ((hst.alloc _ _ _ _).heapReq _) (bindVals_envFit hb he) hr
  | .exhausted .. => trivial
  | .call _ _ hc hb hr =>
    ExecBody.ff hP (fun s hs => hss s (List.mem_cons_of_mem _ hs)) (ExecFunc.ff hP hst hc)
      (bindVals_envFit hb he) hr
  | .callHalt .. => trivial

theorem ExecBlocks.ff {P : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {prev : Option Nat}
    {id : Nat} {st : State} {o : FOut} (hP : P.NoStoreV) (hf : f.NoStoreV) (hst : st.FragFit)
    (he : EnvFit env) (h : ExecBlocks P I f env prev id st o) : o.FF :=
  match h with
  | .goto hb he1 hbody _ hr =>
    let hb' := ExecBody.ff hP (hf _ (List.mem_of_find?_eq_some hb)) hst (enter_envFit he1 he) hbody
    ExecBlocks.ff hP hf hb'.2 hb'.1 hr
  | .ret hb he1 hbody _ =>
    (ExecBody.ff hP (hf _ (List.mem_of_find?_eq_some hb)) hst (enter_envFit he1 he) hbody).2
  | .halt .. => trivial
  | .bodyHalt .. => trivial

theorem ExecFunc.ff {P : HSection} {I : ExecutionEnv} {name : String} {args : List Val}
    {st : State} {o : FOut} (hP : P.NoStoreV) (hst : st.FragFit) (h : ExecFunc P I name args st o) :
    o.FF :=
  match h with
  | .mk hf _ hp hr => ExecBlocks.ff hP (hP _ (List.mem_of_find?_eq_some hf)) hst (bindVals_envFit hp EnvFit.empty) hr

end

end Fe.Sonatina.H
