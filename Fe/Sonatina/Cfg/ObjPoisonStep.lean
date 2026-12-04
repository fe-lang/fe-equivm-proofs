import Fe.Sonatina.Cfg.ObjPoison

/-!
# A step on the poison relation (`s3/enumtier`, step 2)

`IResP (stepInst .. st ..) (stepInst .. st' ..)` for `StP st' st`: the output's step is the input's, or the input's is `ub`
(a read of a poison cell is).  It holds for every instruction but `obj.load`, `enum.get_tag`, `enum.assert_variant_ref`
(they read whether a cell is written, which the output's `init`ed cells do not say) and `objStoreV` (it writes poison).
`hstep_P` is `hstep_erase` for the relation: a step of the output from `st'` is matched by a step of the input from `st`, or the input is `ub`.
-/

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina

/-- The input's result against the output's: where the input is `ub` the output is anything. -/
def IResP : IRes → IRes → Prop
  | .ub, _ => True
  | .ok vs st, .ok vs' st' => vs = vs' ∧ StP st' st
  | .exit e, .exit e' => e = e'
  | .stuck w, .stuck w' => w = w'
  | .diverge, .diverge => True
  | _, _ => False

theorem liftFe_P {α : Type} (I : ExecutionEnv) {st' st : State} (h : StP st' st) (m : FeM α)
    (k k' : α → State → IRes)
    (hk : ∀ a w, IResP (k a { st with world := w }) (k' a { st' with world := w })) :
    IResP (liftFe I st m k) (liftFe I st' m k') := by
  unfold liftFe
  rw [h.world]
  split
  · trivial
  · exact rfl
  · exact hk _ _

theorem callH_P (I : ExecutionEnv) {st' st : State} (h : StP st' st) (ar : Range) (al : Nat) (rr : Range)
    (rl : UInt256) (fe : ByteArray → FeM (UInt256 × ByteArray)) :
    IResP (callH I st ar al rr rl fe) (callH I st' ar al rr rl fe) := by
  unfold callH
  split
  · trivial
  · rename_i input hin
    rw [h.readBytes hin]
    exact liftFe_P I h _ _ _ fun a w => by
      rcases a with ⟨z, o⟩
      exact ⟨rfl, (h.setWorld w).writeBytes _ _⟩

set_option hygiene false in
/-- The leaves of `p_ires`. -/
macro "p_leaf" : tactic => `(tactic| first
  | exact trivial
  | exact ⟨rfl, h⟩
  | exact ⟨rfl, h.setWorld _⟩
  | exact ⟨rfl, h.writeBytes _ _⟩
  | exact ⟨rfl, (h.setWorld _).writeBytes _ _⟩
  | exact ⟨rfl, h.write_cells _ _⟩
  | exact ⟨rfl, h.write_copy _ _ _⟩
  | exact rfl)

set_option hygiene false in
macro "p_read" : tactic => `(tactic| first
  | simp only [StP.readBytes h ‹_›]
  | simp only [StP.load h ‹_›]
  | simp only [StP.loadTy h _ _ _ _ ‹_›])

set_option hygiene false in
macro "p_ires" : tactic => `(tactic| repeat' first
  | exact evmH_P _ h _ _
  | p_read
  | refine callH_P _ h _ _ _ _ _
  | refine liftFe_P _ h _ _ _ (fun _ _ => ?_)
  | split
  | p_leaf)

set_option hygiene false in
macro "p_rw" : tactic => `(tactic| (try simp only [h.word, h.uword, h.word_apply, h.uword_apply, h.addrOf, h.range, h.world]))

theorem evmH_P_memFree (I : ExecutionEnv) {st' st : State} (h : StP st' st) (op : EvmOp) (args : List Val)
    (hm : op.memFree = true) : IResP (evmH I st op args) (evmH I st' op args) := by
  unfold evmH
  dsimp only
  simp only [hm, h.uword, h.uword_apply, if_true]
  split
  · exact rfl
  · exact liftFe_P I h _ _ _ fun (a : List Sonatina.Val) w => by
      cases hmm : a.mapM ofSonatina <;> simp [hmm, IResP, h.setWorld w]

theorem evmH_P_mload (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .mload args) (evmH I st' .mload args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_mstore (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .mstore args) (evmH I st' .mstore args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_mstore8 (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .mstore8 args) (evmH I st' .mstore8 args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_keccak256 (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .keccak256 args) (evmH I st' .keccak256 args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_mcopy (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .mcopy args) (evmH I st' .mcopy args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_log (I : ExecutionEnv) {st' st : State} (h : StP st' st) (k : Nat) (args : List Val) :
    IResP (evmH I st (.log k) args) (evmH I st' (.log k) args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_calldataCopy (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .calldataCopy args) (evmH I st' .calldataCopy args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_codeCopy (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .codeCopy args) (evmH I st' .codeCopy args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_extCodeCopy (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .extCodeCopy args) (evmH I st' .extCodeCopy args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_returnDataCopy (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .returnDataCopy args) (evmH I st' .returnDataCopy args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_create (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .create args) (evmH I st' .create args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_create2 (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .create2 args) (evmH I st' .create2 args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_call (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .call args) (evmH I st' .call args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_staticCall (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .staticCall args) (evmH I st' .staticCall args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_delegateCall (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .delegateCall args) (evmH I st' .delegateCall args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P_callCode (I : ExecutionEnv) {st' st : State} (h : StP st' st) (args : List Val) :
    IResP (evmH I st .callCode args) (evmH I st' .callCode args) := by
  unfold evmH
  dsimp only
  p_rw
  p_ires

theorem evmH_P (I : ExecutionEnv) {st' st : State} (h : StP st' st) (op : EvmOp) (args : List Val) :
    IResP (evmH I st op args) (evmH I st' op args) := by
  by_cases hm : op.memFree = true
  · exact evmH_P_memFree I h op args hm
  · cases op <;> first
    | exact absurd rfl hm
    | exact evmH_P_mload I h args
    | exact evmH_P_mstore I h args
    | exact evmH_P_mstore8 I h args
    | exact evmH_P_keccak256 I h args
    | exact evmH_P_mcopy I h args
    | exact evmH_P_log I h _ args
    | exact evmH_P_calldataCopy I h args
    | exact evmH_P_codeCopy I h args
    | exact evmH_P_extCodeCopy I h args
    | exact evmH_P_returnDataCopy I h args
    | exact evmH_P_create I h args
    | exact evmH_P_create2 I h args
    | exact evmH_P_call I h args
    | exact evmH_P_staticCall I h args
    | exact evmH_P_delegateCall I h args
    | exact evmH_P_callCode I h args
    | exact (by simp [evmH, EvmOp.arity]; exact rfl)

set_option hygiene false in
macro "p_inst" : tactic => `(tactic| (unfold stepInst; dsimp only; (try simp only [h.word, h.uword, h.word_apply, h.uword_apply, h.binVal, h.castVal, h.addrOf, h.range]); p_ires))

theorem stepInst_P_bin (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (bop : BinOp) (a b : Operand) :
    IResP (stepInst c I env st (.base (.bin bop a b))) (stepInst c I env st' (.base (.bin bop a b))) := by
  p_inst

theorem stepInst_P_cmp (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (cop : CmpOp) (a b : Operand) :
    IResP (stepInst c I env st (.base (.cmp cop a b))) (stepInst c I env st' (.base (.cmp cop a b))) := by
  p_inst

theorem stepInst_P_isZero (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand) :
    IResP (stepInst c I env st (.base (.isZero a))) (stepInst c I env st' (.base (.isZero a))) := by
  p_inst

theorem stepInst_P_not (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand) :
    IResP (stepInst c I env st (.base (.not a))) (stepInst c I env st' (.base (.not a))) := by
  p_inst

theorem stepInst_P_neg (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand) :
    IResP (stepInst c I env st (.base (.neg a))) (stepInst c I env st' (.base (.neg a))) := by
  p_inst

theorem stepInst_P_clz (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand) :
    IResP (stepInst c I env st (.base (.clz a))) (stepInst c I env st' (.base (.clz a))) := by
  p_inst

theorem stepInst_P_ctz (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand) :
    IResP (stepInst c I env st (.base (.ctz a))) (stepInst c I env st' (.base (.ctz a))) := by
  p_inst

theorem stepInst_P_ovf (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (oop : OvfOp) (a b : Operand) :
    IResP (stepInst c I env st (.base (.ovf oop a b))) (stepInst c I env st' (.base (.ovf oop a b))) := by
  p_inst

theorem stepInst_P_sat (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (sop : SatOp) (a b : Operand) (ty : Ty) :
    IResP (stepInst c I env st (.base (.sat sop a b ty))) (stepInst c I env st' (.base (.sat sop a b ty))) := by
  p_inst

theorem stepInst_P_cast (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (cop : CastOp) (a : Operand) (ty : Ty) :
    IResP (stepInst c I env st (.base (.cast cop a ty))) (stepInst c I env st' (.base (.cast cop a ty))) := by
  p_inst

theorem stepInst_P_select (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (cnd a b : Operand) :
    IResP (stepInst c I env st (.base (.select cnd a b))) (stepInst c I env st' (.base (.select cnd a b))) := by
  p_inst

theorem stepInst_P_evm (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (eop : EvmOp) (args : List Operand) :
    IResP (stepInst c I env st (.base (.evm eop args))) (stepInst c I env st' (.base (.evm eop args))) := by
  p_inst

theorem stepInst_P_mload (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand) (ty : Ty) :
    IResP (stepInst c I env st (.base (.mload a ty))) (stepInst c I env st' (.base (.mload a ty))) := by
  p_inst

theorem stepInst_P_mstore (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a v : Operand) (ty : Ty) :
    IResP (stepInst c I env st (.base (.mstore a v ty))) (stepInst c I env st' (.base (.mstore a v ty))) := by
  p_inst

theorem stepInst_P_memzero (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (d l : Operand) :
    IResP (stepInst c I env st (.base (.memzero d l))) (stepInst c I env st' (.base (.memzero d l))) := by
  p_inst

theorem stepInst_P_malloc (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand) :
    IResP (stepInst c I env st (.base (.malloc a))) (stepInst c I env st' (.base (.malloc a))) := by
  p_inst

theorem stepInst_P_alloca (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (ty : Ty) :
    IResP (stepInst c I env st (.base (.alloca ty))) (stepInst c I env st' (.base (.alloca ty))) := by
  p_inst

theorem stepInst_P_symAddr (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (s : String) :
    IResP (stepInst c I env st (.base (.symAddr s))) (stepInst c I env st' (.base (.symAddr s))) := by
  p_inst

theorem stepInst_P_symSize (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (s : String) :
    IResP (stepInst c I env st (.base (.symSize s))) (stepInst c I env st' (.base (.symSize s))) := by
  p_inst

theorem stepInst_P_funcPtr (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (f : String) :
    IResP (stepInst c I env st (.base (.funcPtr f))) (stepInst c I env st' (.base (.funcPtr f))) := by
  p_inst

theorem stepInst_P_blackBox (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand) :
    IResP (stepInst c I env st (.base (.blackBox a))) (stepInst c I env st' (.base (.blackBox a))) := by
  p_inst

theorem stepInst_P_insertValue (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a b d : Operand) :
    IResP (stepInst c I env st (.base (.insertValue a b d))) (stepInst c I env st' (.base (.insertValue a b d))) := by
  p_inst

theorem stepInst_P_extractValue (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a b : Operand) :
    IResP (stepInst c I env st (.base (.extractValue a b))) (stepInst c I env st' (.base (.extractValue a b))) := by
  p_inst

theorem stepInst_P_keccakWords (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (ws : List Operand) :
    IResP (stepInst c I env st (.base (.keccakWords ws))) (stepInst c I env st' (.base (.keccakWords ws))) := by
  p_inst

theorem stepInst_P_call (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (g : String) (args : List Operand) :
    IResP (stepInst c I env st (.base (.call g args))) (stepInst c I env st' (.base (.call g args))) := by
  p_inst

theorem stepInst_P_gep (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    IResP (stepInst c I env st (.gep baseTy base idxs)) (stepInst c I env st' (.gep baseTy base idxs)) := by
  p_inst

theorem stepInst_P_mloadBytes (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a l : Operand) :
    IResP (stepInst c I env st (.mloadBytes a l)) (stepInst c I env st' (.mloadBytes a l)) := by
  p_inst

theorem stepInst_P_truncNuw (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand) (ty : Ty) :
    IResP (stepInst c I env st (.truncNuw a ty)) (stepInst c I env st' (.truncNuw a ty)) := by
  p_inst

theorem stepInst_P_aggMake (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (ty : Ty) (args : List AggArg) :
    IResP (stepInst c I env st (.aggMake ty args)) (stepInst c I env st' (.aggMake ty args)) := by
  p_inst

theorem stepInst_P_extractConst (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand) (idx : Nat) :
    IResP (stepInst c I env st (.extractConst a idx)) (stepInst c I env st' (.extractConst a idx)) := by
  p_inst

theorem stepInst_P_enumMake (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (name : String)
    (variant : Nat) (args : List AggArg) :
    IResP (stepInst c I env st (.enumMake name variant args)) (stepInst c I env st' (.enumMake name variant args)) := by
  p_inst

theorem stepInst_P_enumTag (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand) :
    IResP (stepInst c I env st (.enumTag a)) (stepInst c I env st' (.enumTag a)) := by
  p_inst

theorem stepInst_P_enumIsVariant (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand)
    (variant : Nat) : IResP (stepInst c I env st (.enumIsVariant a variant)) (stepInst c I env st' (.enumIsVariant a variant)) := by
  p_inst

theorem stepInst_P_enumAssertVariant (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand)
    (variant : Nat) : IResP (stepInst c I env st (.enumAssertVariant a variant)) (stepInst c I env st' (.enumAssertVariant a variant)) := by
  p_inst

theorem stepInst_P_enumProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (name : String)
    (obj : Operand) (variant idx : Nat) : IResP (stepInst c I env st (.enumProj name obj variant idx)) (stepInst c I env st' (.enumProj name obj variant idx)) := by
  p_inst

theorem stepInst_P_enumExtract (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand)
    (variant idx : Nat) : IResP (stepInst c I env st (.enumExtract a variant idx)) (stepInst c I env st' (.enumExtract a variant idx)) := by
  p_inst

theorem stepInst_P_divOvf (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (dop : DivOvfOp) (a b : Operand) :
    IResP (stepInst c I env st (.divOvf dop a b)) (stepInst c I env st' (.divOvf dop a b)) := by
  p_inst

theorem stepInst_P_bswap (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (a : Operand) :
    IResP (stepInst c I env st (.bswap a)) (stepInst c I env st' (.bswap a)) := by
  p_inst

theorem stepInst_P_objAlloc (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (ty : Ty) :
    IResP (stepInst c I env st (.objAlloc ty)) (stepInst c I env st' (.objAlloc ty)) := by
  p_inst

theorem stepInst_P_objProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    IResP (stepInst c I env st (.objProj baseTy base idxs)) (stepInst c I env st' (.objProj baseTy base idxs)) := by
  p_inst

theorem stepInst_P_objIndex (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (baseTy : Ty) (base idx : Operand) :
    IResP (stepInst c I env st (.objIndex baseTy base idx)) (stepInst c I env st' (.objIndex baseTy base idx)) := by
  p_inst

theorem stepInst_P_objStore (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (ty : Ty) (obj val : Operand) :
    IResP (stepInst c I env st (.objStore ty obj val)) (stepInst c I env st' (.objStore ty obj val)) := by
  p_inst

theorem stepInst_P_objMaterializeStack (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (ty : Ty) (obj : Operand) :
    IResP (stepInst c I env st (.objMaterializeStack ty obj)) (stepInst c I env st' (.objMaterializeStack ty obj)) := by
  p_inst

theorem stepInst_P_constRef (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (ty : Ty) (g : String) :
    IResP (stepInst c I env st (.constRef ty g)) (stepInst c I env st' (.constRef ty g)) := by
  p_inst

theorem stepInst_P_constProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    IResP (stepInst c I env st (.constProj baseTy base idxs)) (stepInst c I env st' (.constProj baseTy base idxs)) := by
  p_inst

theorem stepInst_P_constIndex (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (baseTy : Ty) (base idx : Operand) :
    IResP (stepInst c I env st (.constIndex baseTy base idx)) (stepInst c I env st' (.constIndex baseTy base idx)) := by
  p_inst

theorem stepInst_P_constLoad (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (ty : Ty) (ref : Operand) :
    IResP (stepInst c I env st (.constLoad ty ref)) (stepInst c I env st' (.constLoad ty ref)) := by
  p_inst

theorem stepInst_P (c : Ctx) (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (i : HInst)
    (hv : ∀ ty o v, i ≠ .objStoreV ty o v) (hl : ∀ ty o, i ≠ .objLoad ty o) (ht : ∀ n o, i ≠ .enumGetTag n o)
    (hr : ∀ n o v, i ≠ .enumAssertVariantRef n o v) :
    IResP (stepInst c I env st i) (stepInst c I env st' i) := by
  match i with
  | .base i =>
    match i with
    | .bin .. => exact stepInst_P_bin c I env h _ _ _
    | .cmp .. => exact stepInst_P_cmp c I env h _ _ _
    | .isZero .. => exact stepInst_P_isZero c I env h _
    | .not .. => exact stepInst_P_not c I env h _
    | .neg .. => exact stepInst_P_neg c I env h _
    | .clz .. => exact stepInst_P_clz c I env h _
    | .ctz .. => exact stepInst_P_ctz c I env h _
    | .ovf .. => exact stepInst_P_ovf c I env h _ _ _
    | .sat .. => exact stepInst_P_sat c I env h _ _ _ _
    | .cast .. => exact stepInst_P_cast c I env h _ _ _
    | .select .. => exact stepInst_P_select c I env h _ _ _
    | .evm .. => exact stepInst_P_evm c I env h _ _
    | .mload .. => exact stepInst_P_mload c I env h _ _
    | .mstore .. => exact stepInst_P_mstore c I env h _ _ _
    | .memzero .. => exact stepInst_P_memzero c I env h _ _
    | .malloc .. => exact stepInst_P_malloc c I env h _
    | .alloca .. => exact stepInst_P_alloca c I env h _
    | .symAddr .. => exact stepInst_P_symAddr c I env h _
    | .symSize .. => exact stepInst_P_symSize c I env h _
    | .funcPtr .. => exact stepInst_P_funcPtr c I env h _
    | .blackBox .. => exact stepInst_P_blackBox c I env h _
    | .insertValue .. => exact stepInst_P_insertValue c I env h _ _ _
    | .extractValue .. => exact stepInst_P_extractValue c I env h _ _
    | .keccakWords .. => exact stepInst_P_keccakWords c I env h _
    | .call .. => exact stepInst_P_call c I env h _ _
  | .gep .. => exact stepInst_P_gep c I env h _ _ _
  | .mloadBytes .. => exact stepInst_P_mloadBytes c I env h _ _
  | .truncNuw .. => exact stepInst_P_truncNuw c I env h _ _
  | .aggMake .. => exact stepInst_P_aggMake c I env h _ _
  | .extractConst .. => exact stepInst_P_extractConst c I env h _ _
  | .enumMake .. => exact stepInst_P_enumMake c I env h _ _ _
  | .enumTag .. => exact stepInst_P_enumTag c I env h _
  | .enumIsVariant .. => exact stepInst_P_enumIsVariant c I env h _ _
  | .enumAssertVariant .. => exact stepInst_P_enumAssertVariant c I env h _ _
  | .enumExtract .. => exact stepInst_P_enumExtract c I env h _ _ _
  | .enumGetTag .. => exact absurd rfl (ht _ _)
  | .enumAssertVariantRef .. => exact absurd rfl (hr _ _ _)
  | .enumProj .. => exact stepInst_P_enumProj c I env h _ _ _ _
  | .divOvf .. => exact stepInst_P_divOvf c I env h _ _ _
  | .bswap .. => exact stepInst_P_bswap c I env h _
  | .objAlloc .. => exact stepInst_P_objAlloc c I env h _
  | .objProj .. => exact stepInst_P_objProj c I env h _ _ _
  | .objIndex .. => exact stepInst_P_objIndex c I env h _ _ _
  | .objLoad .. => exact absurd rfl (hl _ _)
  | .objStore .. => exact stepInst_P_objStore c I env h _ _ _
  | .objStoreV .. => exact absurd rfl (hv _ _ _)
  | .objMaterializeStack .. => exact stepInst_P_objMaterializeStack c I env h _ _
  | .constRef .. => exact stepInst_P_constRef c I env h _ _
  | .constProj .. => exact stepInst_P_constProj c I env h _ _ _
  | .constIndex .. => exact stepInst_P_constIndex c I env h _ _ _
  | .constLoad .. => exact stepInst_P_constLoad c I env h _ _



/-! ## Terminators -/

/-- A terminator's result of the input against the output's. -/
def TResP : TRes → TRes → Prop
  | .halt .ub, _ => True
  | .goto d, .goto d' => d = d'
  | .ret vs, .ret vs' => vs = vs'
  | .halt o, .halt o' => o = o'
  | .stuck w, .stuck w' => w = w'
  | .diverge, .diverge => True
  | _, _ => False

set_option hygiene false in
macro "t_ires" : tactic => `(tactic| repeat' first
  | p_read
  | split
  | exact trivial
  | exact rfl)

theorem stepTerm_P (I : ExecutionEnv) (env : HEnv) {st' st : State} (h : StP st' st) (t : HTerm) :
    TResP (stepTerm I env st t) (stepTerm I env st' t) := by
  unfold stepTerm
  cases t with
  | base t =>
    dsimp only
    simp only [h.word, h.word_apply, h.range, h.world, h.uword, h.uword_apply]
    cases t <;> (dsimp only; t_ires)
  | returnCode o l =>
    dsimp only
    simp only [h.word, h.word_apply, h.world]
    t_ires
  | revertWord s w =>
    dsimp only
    simp only [h.word, h.word_apply, h.world]
    t_ires
  | returnWord w =>
    dsimp only
    simp only [h.word_apply, h.world]
    t_ires
  | revertBareWord w =>
    dsimp only
    simp only [h.word_apply]
    t_ires

/-! ## Allocation -/

/-- An allocation of the same block on both sides. -/
theorem StP.alloc {st' st : State} (h : StP st' st) (k : BlockKind) (hk : k.erase = k) (n a : Nat)
    (fresh : List UInt8) : StP (st'.alloc k n a fresh) (st.alloc k n a fresh) := by
  refine ⟨h.world, h.heapReq, by simp [State.alloc, h.size], ?_, h.pf.alloc _ _ _ _⟩
  intro b blk hb
  simp only [State.alloc, Array.getElem?_push] at hb ⊢
  split at hb
  · rename_i hbs
    rw [h.size, if_pos hbs]
    cases hb
    refine ⟨_, rfl, rfl, rfl, hk.symm, by simp, fun i => Or.inr ?_⟩
    have : ∃ x, ((fresh.map MByte.byte).toArray).getD i (MByte.byte 0) = MByte.byte x := by
      rw [Array.getD_eq_getD_getElem?]
      cases hf : (fresh.map MByte.byte).toArray[i]? with
      | none => exact ⟨0, rfl⟩
      | some c => simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hf
                  obtain ⟨x, -, rfl⟩ := hf
                  exact ⟨x, rfl⟩
    obtain ⟨x, hx⟩ := this
    change ((fresh.map MByte.byte).toArray.getD i (MByte.byte 0)) = ((fresh.map MByte.byte).toArray.getD i (MByte.byte 0)).init
    rw [hx]; rfl
  · rename_i hbs
    rw [h.size, if_neg hbs]
    exact h.blocks b blk hb

end Fe.Sonatina.H
