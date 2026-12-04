import Fe.Sonatina.H.Sem
import Fe.Sonatina.Spill

/-!
# H never ends a run in a panic

The exits of a run of H come from `stepInst`'s model library operations and its static
violations, and from `stepTerm`'s terminals.  The model library's operations the interpreter
runs never panic (`NoPanic`, `Spill.lean`); the static violations are `static`, `oob` and `trap`.
So no run of the runtime or of the constructor ends in `.ends (.error (.panic c))`
(`Object.runtime_noPanic`, `Object.deploy_noPanic`).  The spill route needs it: the spilled
machine IR can panic (`spillClobbered`) where H cannot, so a machine panic must be excused by `ub`.

An instruction or terminator H gains costs one line here at most: `np_ires` proves
`(stepInst c I env st i).NP` and `(stepTerm I env st t).NP` by splitting the match and closing
each leaf with `trivial`, `liftFe_np` and the library lemmas it lists; a model library operation
it does not list takes one more alternative there.  A new rule of `ExecBody`, `ExecBlocks` or
`ExecFunc` takes one arm in the three mutual theorems.
-/

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina

/-- An instruction's result is not an exit by a panic. -/
def IRes.NP : IRes → Prop
  | .exit e => ∀ c, e ≠ .panic c
  | _ => True

/-- A terminator's result is not a halt by a panic. -/
def Outcome.NP : Outcome → Prop
  | .ends (.error (.panic _)) => False
  | _ => True

def TRes.NP : TRes → Prop
  | .halt o => o.NP
  | _ => True

def BOut.NP : BOut → Prop
  | .halt o => o.NP
  | _ => True

def FOut.NP : FOut → Prop
  | .halt o => o.NP
  | _ => True

theorem liftFe_np {α : Type} (I : ExecutionEnv) (st : State) (m : FeM α) (k : α → State → IRes)
    (hm : NoPanic m) (hk : ∀ a st', (k a st').NP) : (liftFe I st m k).NP := by
  unfold liftFe
  split
  · trivial
  · next e h => exact fun c he => hm I st.world c (by rw [h, he])
  · next a w h => exact hk a _

theorem Outcome.np_exit {e : Exit World} (h : ∀ c, e ≠ .panic c) : (Outcome.ends (.error e)).NP := by
  cases e <;> first | exact trivial | exact (h _ rfl).elim

theorem np_halt_of_exec {α : Type} {m : FeM α} (hm : NoPanic m) {I : ExecutionEnv} {w : World}
    {e : Exit World} (h : m.exec I w = some (.error e)) : (TRes.halt (.ends (.error e))).NP :=
  Outcome.np_exit fun c he => hm I w c (by rw [h, he])

theorem noPanic_messageCore (g : UInt256) (s r t : AccountAddress) (v v' : UInt256)
    (inp : ByteArray) (p : Bool) : NoPanic (messageCore g s r t v v' inp p) := by
  unfold messageCore; no_panic; exact noPanic_next

theorem noPanic_createCore (salt : Option ByteArray) (v : UInt256) (init : ByteArray) :
    NoPanic (createCore salt v init) := by
  unfold createCore; no_panic; exact noPanic_next

theorem callH_np (I : ExecutionEnv) (st : State) (ar : Range) (al : Nat) (rr : Range) (rl : UInt256)
    (fe : ByteArray → FeM (UInt256 × ByteArray)) (hm : ∀ input, NoPanic (fe input)) :
    (callH I st ar al rr rl fe).NP := by
  unfold callH
  split
  · trivial
  · exact liftFe_np _ _ _ _ (hm _) (fun _ _ => trivial)

/-- The leaves of `np_ires`: what closes a goal without splitting it. -/
macro "np_leaf" : tactic => `(tactic| first
  | (simp only [IRes.NP, TRes.NP, Outcome.NP, reduceCtorEq, ne_eq, not_false_eq_true,
      implies_true]; done)
  | exact trivial
  | exact noPanic_evmRun _ _
  | exact noPanic_emit _ _
  | exact noPanic_createCore _ _ _
  | exact noPanic_selfdestruct _
  | exact np_halt_of_exec (noPanic_selfdestruct _) ‹_›
  | exact NoPanic.bind NoPanic.read fun _ => noPanic_messageCore _ _ _ _ _ _ _ _)

theorem evmH_np (I : ExecutionEnv) (st : State) (op : EvmOp) (args : List Val) :
    (evmH I st op args).NP := by
  unfold evmH
  dsimp only
  repeat' first
    | np_leaf
    | refine callH_np _ _ _ _ _ _ _ (fun _ => ?_)
    | refine liftFe_np _ _ _ _ ?_ (fun _ _ => ?_)
    | split

/-- Prove `(stepInst ..).NP` or `(stepTerm ..).NP`: split the matches and close each leaf. -/
macro "np_ires" : tactic => `(tactic| repeat' first
  | exact evmH_np _ _ _ _
  | np_leaf
  | refine callH_np _ _ _ _ _ _ _ (fun _ => ?_)
  | refine liftFe_np _ _ _ _ ?_ (fun _ _ => ?_)
  | split)

/-- Prove `(stepInst c I env st (constructor ..)).NP`: unfold the match on the instruction, then
    `np_ires`.  One lemma per constructor keeps each under the default heartbeat limit. -/
macro "np_inst" : tactic => `(tactic| (unfold stepInst; dsimp only; np_ires))

theorem stepInst_np_bin (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (bop : BinOp) (a b : Operand) :
    (stepInst c I env st (.base (.bin bop a b))).NP := by
  np_inst

theorem stepInst_np_cmp (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (cop : CmpOp) (a b : Operand) :
    (stepInst c I env st (.base (.cmp cop a b))).NP := by
  np_inst

theorem stepInst_np_isZero (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.isZero a))).NP := by
  np_inst

theorem stepInst_np_not (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.not a))).NP := by
  np_inst

theorem stepInst_np_neg (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.neg a))).NP := by
  np_inst

theorem stepInst_np_clz (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.clz a))).NP := by
  np_inst

theorem stepInst_np_ctz (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.ctz a))).NP := by
  np_inst

theorem stepInst_np_ovf (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (oop : OvfOp) (a b : Operand) :
    (stepInst c I env st (.base (.ovf oop a b))).NP := by
  np_inst

theorem stepInst_np_sat (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (sop : SatOp) (a b : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.sat sop a b ty))).NP := by
  np_inst

theorem stepInst_np_cast (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (cop : CastOp) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.cast cop a ty))).NP := by
  np_inst

theorem stepInst_np_select (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (cnd a b : Operand) :
    (stepInst c I env st (.base (.select cnd a b))).NP := by
  np_inst

theorem stepInst_np_evm (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (eop : EvmOp) (args : List Operand) :
    (stepInst c I env st (.base (.evm eop args))).NP := by
  np_inst

theorem stepInst_np_mload (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.mload a ty))).NP := by
  np_inst

theorem stepInst_np_mstore (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a v : Operand) (ty : Ty) :
    (stepInst c I env st (.base (.mstore a v ty))).NP := by
  np_inst

theorem stepInst_np_memzero (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (d l : Operand) :
    (stepInst c I env st (.base (.memzero d l))).NP := by
  np_inst

theorem stepInst_np_malloc (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.malloc a))).NP := by
  np_inst

theorem stepInst_np_alloca (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) :
    (stepInst c I env st (.base (.alloca ty))).NP := by
  np_inst

theorem stepInst_np_symAddr (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (s : String) :
    (stepInst c I env st (.base (.symAddr s))).NP := by
  np_inst

theorem stepInst_np_symSize (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (s : String) :
    (stepInst c I env st (.base (.symSize s))).NP := by
  np_inst

theorem stepInst_np_funcPtr (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (f : String) :
    (stepInst c I env st (.base (.funcPtr f))).NP := by
  np_inst

theorem stepInst_np_blackBox (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.base (.blackBox a))).NP := by
  np_inst

theorem stepInst_np_insertValue (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a b d : Operand) :
    (stepInst c I env st (.base (.insertValue a b d))).NP := by
  np_inst

theorem stepInst_np_extractValue (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a b : Operand) :
    (stepInst c I env st (.base (.extractValue a b))).NP := by
  np_inst

theorem stepInst_np_keccakWords (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ws : List Operand) :
    (stepInst c I env st (.base (.keccakWords ws))).NP := by
  np_inst

theorem stepInst_np_call (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (g : String) (args : List Operand) :
    (stepInst c I env st (.base (.call g args))).NP := by
  np_inst

theorem stepInst_np_gep (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.gep baseTy base idxs)).NP := by
  np_inst

theorem stepInst_np_mloadBytes (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a l : Operand) :
    (stepInst c I env st (.mloadBytes a l)).NP := by
  np_inst

theorem stepInst_np_truncNuw (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) (ty : Ty) :
    (stepInst c I env st (.truncNuw a ty)).NP := by
  np_inst

theorem stepInst_np_aggMake (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (args : List AggArg) :
    (stepInst c I env st (.aggMake ty args)).NP := by
  np_inst

theorem stepInst_np_extractConst (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) (idx : Nat) :
    (stepInst c I env st (.extractConst a idx)).NP := by
  np_inst

theorem stepInst_np_enumMake (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (name : String)
    (variant : Nat) (args : List AggArg) :
    (stepInst c I env st (.enumMake name variant args)).NP := by
  np_inst

theorem stepInst_np_enumTag (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.enumTag a)).NP := by
  np_inst

theorem stepInst_np_enumIsVariant (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand)
    (variant : Nat) : (stepInst c I env st (.enumIsVariant a variant)).NP := by
  np_inst

theorem stepInst_np_enumAssertVariant (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand)
    (variant : Nat) : (stepInst c I env st (.enumAssertVariant a variant)).NP := by
  np_inst

theorem stepInst_np_enumGetTag (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (name : String)
    (obj : Operand) : (stepInst c I env st (.enumGetTag name obj)).NP := by
  np_inst

theorem stepInst_np_enumAssertVariantRef (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State)
    (name : String) (obj : Operand) (variant : Nat) :
    (stepInst c I env st (.enumAssertVariantRef name obj variant)).NP := by
  np_inst

theorem stepInst_np_enumProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (name : String)
    (obj : Operand) (variant idx : Nat) : (stepInst c I env st (.enumProj name obj variant idx)).NP := by
  np_inst

theorem stepInst_np_enumExtract (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand)
    (variant idx : Nat) : (stepInst c I env st (.enumExtract a variant idx)).NP := by
  np_inst

theorem stepInst_np_divOvf (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (dop : DivOvfOp) (a b : Operand) :
    (stepInst c I env st (.divOvf dop a b)).NP := by
  np_inst

theorem stepInst_np_bswap (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (a : Operand) :
    (stepInst c I env st (.bswap a)).NP := by
  np_inst

theorem stepInst_np_objAlloc (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) :
    (stepInst c I env st (.objAlloc ty)).NP := by
  np_inst

theorem stepInst_np_objProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.objProj baseTy base idxs)).NP := by
  np_inst

theorem stepInst_np_objIndex (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base idx : Operand) :
    (stepInst c I env st (.objIndex baseTy base idx)).NP := by
  np_inst

theorem stepInst_np_objLoad (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (obj : Operand) :
    (stepInst c I env st (.objLoad ty obj)).NP := by
  np_inst

theorem stepInst_np_objStore (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (obj val : Operand) :
    (stepInst c I env st (.objStore ty obj val)).NP := by
  np_inst

theorem stepInst_np_objStoreV (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (obj val : Operand) :
    (stepInst c I env st (.objStoreV ty obj val)).NP := by
  np_inst

theorem stepInst_np_objMaterializeStack (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (obj : Operand) :
    (stepInst c I env st (.objMaterializeStack ty obj)).NP := by
  np_inst

theorem stepInst_np_constRef (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (g : String) :
    (stepInst c I env st (.constRef ty g)).NP := by
  np_inst

theorem stepInst_np_constProj (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    (stepInst c I env st (.constProj baseTy base idxs)).NP := by
  np_inst

theorem stepInst_np_constIndex (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (baseTy : Ty) (base idx : Operand) :
    (stepInst c I env st (.constIndex baseTy base idx)).NP := by
  np_inst

theorem stepInst_np_constLoad (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty) (ref : Operand) :
    (stepInst c I env st (.constLoad ty ref)).NP := by
  np_inst

theorem stepInst_np (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (i : HInst) :
    (stepInst c I env st i).NP := by
  match i with
  | .base i =>
    match i with
    | .bin .. => exact stepInst_np_bin c I env st _ _ _
    | .cmp .. => exact stepInst_np_cmp c I env st _ _ _
    | .isZero .. => exact stepInst_np_isZero c I env st _
    | .not .. => exact stepInst_np_not c I env st _
    | .neg .. => exact stepInst_np_neg c I env st _
    | .clz .. => exact stepInst_np_clz c I env st _
    | .ctz .. => exact stepInst_np_ctz c I env st _
    | .ovf .. => exact stepInst_np_ovf c I env st _ _ _
    | .sat .. => exact stepInst_np_sat c I env st _ _ _ _
    | .cast .. => exact stepInst_np_cast c I env st _ _ _
    | .select .. => exact stepInst_np_select c I env st _ _ _
    | .evm .. => exact stepInst_np_evm c I env st _ _
    | .mload .. => exact stepInst_np_mload c I env st _ _
    | .mstore .. => exact stepInst_np_mstore c I env st _ _ _
    | .memzero .. => exact stepInst_np_memzero c I env st _ _
    | .malloc .. => exact stepInst_np_malloc c I env st _
    | .alloca .. => exact stepInst_np_alloca c I env st _
    | .symAddr .. => exact stepInst_np_symAddr c I env st _
    | .symSize .. => exact stepInst_np_symSize c I env st _
    | .funcPtr .. => exact stepInst_np_funcPtr c I env st _
    | .blackBox .. => exact stepInst_np_blackBox c I env st _
    | .insertValue .. => exact stepInst_np_insertValue c I env st _ _ _
    | .extractValue .. => exact stepInst_np_extractValue c I env st _ _
    | .keccakWords .. => exact stepInst_np_keccakWords c I env st _
    | .call .. => exact stepInst_np_call c I env st _ _
  | .gep .. => exact stepInst_np_gep c I env st _ _ _
  | .mloadBytes .. => exact stepInst_np_mloadBytes c I env st _ _
  | .truncNuw .. => exact stepInst_np_truncNuw c I env st _ _
  | .aggMake .. => exact stepInst_np_aggMake c I env st _ _
  | .extractConst .. => exact stepInst_np_extractConst c I env st _ _
  | .enumMake .. => exact stepInst_np_enumMake c I env st _ _ _
  | .enumTag .. => exact stepInst_np_enumTag c I env st _
  | .enumIsVariant .. => exact stepInst_np_enumIsVariant c I env st _ _
  | .enumAssertVariant .. => exact stepInst_np_enumAssertVariant c I env st _ _
  | .enumExtract .. => exact stepInst_np_enumExtract c I env st _ _ _
  | .enumGetTag .. => exact stepInst_np_enumGetTag c I env st _ _
  | .enumAssertVariantRef .. => exact stepInst_np_enumAssertVariantRef c I env st _ _ _
  | .enumProj .. => exact stepInst_np_enumProj c I env st _ _ _ _
  | .divOvf .. => exact stepInst_np_divOvf c I env st _ _ _
  | .bswap .. => exact stepInst_np_bswap c I env st _
  | .objAlloc .. => exact stepInst_np_objAlloc c I env st _
  | .objProj .. => exact stepInst_np_objProj c I env st _ _ _
  | .objIndex .. => exact stepInst_np_objIndex c I env st _ _ _
  | .objLoad .. => exact stepInst_np_objLoad c I env st _ _
  | .objStore .. => exact stepInst_np_objStore c I env st _ _ _
  | .objStoreV .. => exact stepInst_np_objStoreV c I env st _ _ _
  | .objMaterializeStack .. => exact stepInst_np_objMaterializeStack c I env st _ _
  | .constRef .. => exact stepInst_np_constRef c I env st _ _
  | .constProj .. => exact stepInst_np_constProj c I env st _ _ _
  | .constIndex .. => exact stepInst_np_constIndex c I env st _ _ _
  | .constLoad .. => exact stepInst_np_constLoad c I env st _ _

theorem stepTerm_np (I : ExecutionEnv) (env : HEnv) (st : State) (t : HTerm) :
    (stepTerm I env st t).NP := by
  unfold stepTerm
  dsimp only
  np_ires

mutual

theorem ExecBody.np {P : HSection} {I : ExecutionEnv} {env : HEnv} {ss : List HStmt} {st : State}
    {o : BOut} (h : ExecBody P I env ss st o) : o.NP :=
  match h with
  | .nil => trivial
  | .step _ _ hr => ExecBody.np hr
  | .exit (s := s) hi => by
    have := stepInst_np P.ctx I env st s.inst
    rw [hi] at this
    exact Outcome.np_exit this
  | .ub _ => trivial
  | .alloca _ _ _ _ _ hr => ExecBody.np hr
  | .objAlloc _ _ _ _ _ hr => ExecBody.np hr
  | .malloc _ _ _ _ _ _ _ hr => ExecBody.np hr
  | .exhausted .. => trivial
  | .call _ _ _ _ hr => ExecBody.np hr
  | .callHalt _ _ hc => ExecFunc.np hc

theorem ExecBlocks.np {P : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {prev : Option Nat} {id : Nat} {st : State} {o : FOut} (h : ExecBlocks P I f env prev id st o) :
    o.NP :=
  match h with
  | .goto _ _ _ _ hr => ExecBlocks.np hr
  | .ret .. => trivial
  | .halt (b := b) (env₂ := env₂) (st₂ := st₂) _ _ _ ht => by
    have := stepTerm_np I env₂ st₂ b.term
    rw [ht] at this
    exact this
  | .bodyHalt _ _ hbody => ExecBody.np hbody

theorem ExecFunc.np {P : HSection} {I : ExecutionEnv} {name : String} {args : List Val}
    {st : State} {o : FOut} (h : ExecFunc P I name args st o) : o.NP :=
  match h with
  | .mk _ _ _ hr => ExecBlocks.np hr

end

/-- No run of the runtime ends in a panic. -/
theorem Object.runtime_noPanic (h : Object) (I : ExecutionEnv) (w : World) (c : Nat) :
    ¬ h.Runtime I w (.ends (.error (.panic c))) := fun hr => ExecFunc.np hr

/-- No run of the constructor ends in a panic. -/
theorem Object.deploy_noPanic (h : Object) (args : ByteArray) (I : ExecutionEnv) (w : World)
    (c : Nat) : ¬ h.Deploy args I w (.ends (.error (.panic c))) := fun hr => ExecFunc.np hr

end Fe.Sonatina.H
