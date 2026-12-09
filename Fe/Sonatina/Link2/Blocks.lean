import Fe.Sonatina.Link2.Call
import Fe.Sonatina.Link2.Ops
import Fe.Sonatina.Link2.Slots

/-!
# The blocks of a body (`s4/link2/POC-PLAN.md` §3.4, C11; tip T4c7: C11a)

The checker (`shapeOf`, `Link2/FuncSim.lean`) reads a body as the graph of the N blocks it reaches from the entry, each
carried by one U block (`r.blocks`): per block, the checker's state it starts from, its base, and the state after its
statements, its exit (`BlockSh`).  This file holds what is checked at the blocks' ends, and its soundness:

- a block's terminator against its U block's (`blkTermOk`): a `return` against U's `ret` (A6, `termOk`); a `goto`
  against U's `jump`; a `branch` against U's `br`, the N condition a `bool` (its class in the exit `.word 1 _`) that U
  holds as the `br`'s operand (`condOk`); a block U ends by calling a function with no `ret` (`noRet`): its terminator
  is never run; a block U ends with a halt of its own (`haltOk`, C2's never-return builtins): N's last statement a call
  of `PanicCode` against `revertWord` of `Panic`'s selector and the code, or of `RevertEmpty` against `evm_revert` of
  no bytes (U's terminator carries the call, `carried`), or N's `fail` of an `assert!` without message against
  `revertWord` of `Panic`'s selector and `1`.
- every edge the run may take (`edgeOk`): to the block of the target, carried by the U block `br`/`jump` goes to, with
  no argument (C11a), whose base is weaker than the source's exit (`Abs.le`), so that `Inv` at the source's end gives
  `Inv` at the target's start (`Inv.weaken`).
- A `branch` whose U operand is an immediate: only the side U takes is checked.  N takes the same side because the
  condition is related to the immediate, not because of the immediate alone: `condOk` asks that the exit give the
  condition the class `.word 1 _` and that the plan hold it as that immediate, so `Inv.vals` gives N's `bool` with the
  immediate's value.

The bases are not trusted: `FuncSim.lean`'s finder takes, in reverse postorder, the meet of the exits of the edges into
a block it has read; nothing proves it right.  What is checked, and all the proof reads, is `edgeOk` on every edge, back
edges included.  So a loop's checked base at its header is its invariant, and `funcSim` needs no measure: its induction
is on H's derivation, in which a loop's later turns are sub-derivations (partial correctness: a U run that does not end
has no derivation).

`noRet U g` checks one thing: no block of U's function `g` ends in `ret`.  A `.ret` outcome of `ExecFunc` needs a `ret`
terminator of that function (`noRet_sound`), whatever `g` calls and however its other blocks end.  Nothing about the N
callee is assumed: the call statement is C1's (`callOk`), whose soundness for a halting callee is the callee's
`FuncSim` (`CalleeHalt`).

C11a: no block parameter, no U phi; the slot states of an edge's ends are the same (`Abs.le`).  Its conditions on the
plan (no helper, edge or side block, no U phi, each N block on one U block, no terminator instruction) are checks:
`shapeOf` and `mkBlock` refuse a plan that fails one; nothing assumes them.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HBlock HFunc HModule HTerm HEnv HSection ExecBody ExecBlocks ExecFunc BOut FOut stepTerm
  stepInst TRes evalOp)

/-! ## The checker's states at block boundaries -/

/-- `a` is weaker than `a'`: each value `a` defines, `a'` defines with the same class; `a` is closed (the U values its
    values and roots read are among those it binds); the same slot state. -/
def Abs.le (r : FnRec) (a a' : Abs) : Bool :=
  a.dN.all (fun p => a'.cls p.1 == a.cls p.1) &&
    a.dN.all (fun p => match r.val p.1 with
      | some (.var k) => a.dU.contains k
      | _ => true) &&
    (rootVars r a.slots).all a.dU.contains && a.slots == a'.slots

/-- `Inv` under a state gives `Inv` under a weaker one. -/
theorem Inv.weaken {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a a' : Abs} (h : Inv G s base P b r fr env a') (hle : Abs.le r a a' = true) :
    Inv G s base P b r fr env a := by
  simp only [Abs.le, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem] at hle
  obtain ⟨⟨⟨hcls, hrho⟩, hvars⟩, hsl⟩ := hle
  refine ⟨h.work, h.pending, h.borrows, h.sessions, fun v c hc => ?_, fun v c hc k hk => ?_, by rw [hsl]; exact h.roots,
    hvars, h.body, h.flags, h.envSize, h.baseLe⟩
  · exact h.vals v c ((hcls _ (Abs.mem_of_cls hc)).trans hc)
  · have := hrho _ (Abs.mem_of_cls hc)
    simpa [hk] using this

/-! ## Jumps -/

/-- The frame after a jump to block `j` that passes no argument (`jump`): at `j`'s first statement, with no work. -/
def _root_.Fe.Sem.Frame.jumpTo (fr : Frame) (j : BlockId) : Frame := { fr with block := j, stmt := 0, work := [] }

@[simp] theorem jumpTo_block (fr : Frame) (j : BlockId) : (fr.jumpTo j).block = j := rfl
@[simp] theorem jumpTo_stmt (fr : Frame) (j : BlockId) : (fr.jumpTo j).stmt = 0 := rfl
@[simp] theorem jumpTo_body (fr : Frame) (j : BlockId) : (fr.jumpTo j).body = fr.body := rfl

/-- A local copy of builder B's `RootsInv.jump` (tip s2), until it lands. -/
theorem RootsInv.jumpTo {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {x : SlotAbs} {env : HEnv} (h : RootsInv G s base P b r fr x env) (j : BlockId) :
    RootsInv G s base P b r (fr.jumpTo j) x env := h

/-- `Inv` after a jump that passes no argument. -/
theorem Inv.jumpTo {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} (h : Inv G s base P b r fr env a) (j : BlockId) : Inv G s base P b r (fr.jumpTo j) env a :=
  ⟨rfl, h.pending, h.borrows, h.sessions, h.vals, h.rho, h.roots.jumpTo j, h.varsIn, h.body, h.flags, h.envSize,
    h.baseLe⟩

/-- A frame past its block's statements, with no work: its step runs the block's terminator. -/
structure AtTerm (fr : Frame) (blk : Block) : Prop where
  flags : NoFlags fr.body
  block : fr.body.blocks[fr.block]? = some blk
  stmt : blk.statements[fr.stmt]? = none
  work : fr.work = []

/-- `jump` to a block of no parameter, passing no argument. -/
theorem jump_eq {ρ σ : Type} {fr : Frame} {t : Successor} {blkT : Block} (hf : NoFlags fr.body)
    (hT : fr.body.blocks[t.block]? = some blkT) (hp : blkT.params = #[]) (ha : t.args = #[]) :
    (jump fr t : InterpM ρ σ Frame) = pure (fr.jumpTo t.block) := by
  unfold jump
  have hz : (#[] : Array ValueId).zip (#[] : Array Value) = #[] := Array.zip_eq_empty_iff.mpr (.inl rfl)
  simp only [hT, expectSome_some, pure_bind, hp, ha, List.size_toArray, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, ite_false, Array.mapM_empty, hz, Array.foldlM_empty]
  exact applyFlags_eq (fr := { fr with block := t.block, stmt := 0, work := [] }) hf _

/-- The type a builtin reads the word of, for a parameter of type `ty` passed an integer (`scalarArgs`): the target of
    the capability `ty`, or `ty`; a scalar type. -/
def wordTy? (P : Program) (ty : TypeId) : Option TypeId :=
  ((P.types[ty]?).map fun info => match info.kind with
    | .capability _ target => target
    | _ => ty).filter (scalarTy? P)

theorem wordTy?_spec {P : Program} {ty t : TypeId} {n : Int} (h : wordTy? P ty = some t) :
    scalarTy? P t = true ∧ Fold.scalarArgsP P #[ty] #[.int n] = some (#[t], #[.int n]) := by
  simp only [wordTy?, Option.filter_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨info, hi, rfl⟩, hs⟩ := h
  refine ⟨hs, ?_⟩
  have hz : (#[ty].zip #[Value.int n]) = #[(ty, .int n)] := by simp
  simp only [Fold.scalarArgsP, hz]
  rw [Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, hi]
  split <;> rename_i heq <;> simp_all

section Steps

variable (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv)

theorem step_atTerm {fr : Frame} {blk : Block} {rest : List Frame} (h : AtTerm fr blk) :
    (Sem.step P host ⟨fr :: rest⟩ : InterpM Env World (Machine ⊕ Value)) =
      execTerminator P host ⟨fr :: rest⟩ fr rest blk.terminator := by
  simp only [Sem.step, h.block, expectSome_some, pure_bind, h.work, h.stmt, applyFlags_eq h.flags]

/-- `goto t` to a block of no parameter, passing no argument: one step. -/
theorem stepTo_goto {fr : Frame} {blk blkT : Block} {t : Successor} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtTerm fr blk) (ht : blk.terminator = .goto t) (hT : fr.body.blocks[t.block]? = some blkT)
    (hp : blkT.params = #[]) (ha : t.args = #[]) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.jumpTo t.block :: rest⟩ s w := by
  unfold StepTo
  rw [step_atTerm P host h, ht]
  simp only [execTerminator, jump_eq h.flags hT hp ha, pure_bind]
  rfl

/-- `branch c t e` on the `bool` `bb`, to a block of no parameter, passing no argument: one step. -/
theorem stepTo_branch {fr : Frame} {blk blkT : Block} {c : Operand} {t e : Successor} {bb : Bool} {rest : List Frame}
    {s : InterpState} {w : World} (h : AtTerm fr blk) (ht : blk.terminator = .branch c t e)
    (hc : fr.env[c.value]? = some (some (.bool bb))) (hT : fr.body.blocks[(if bb then t else e).block]? = some blkT)
    (hp : blkT.params = #[]) (ha : (if bb then t else e).args = #[]) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.jumpTo (if bb then t else e).block :: rest⟩ s w := by
  unfold StepTo
  rw [step_atTerm P host h, ht]
  simp only [execTerminator, Frame.value, hc, pure_bind, jump_eq h.flags hT hp ha]
  rfl

/-- `fail` of an `assert!` without message: the panic `0x01`. -/
theorem stepExits_fail {fr : Frame} {blk : Block} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtTerm fr blk) (ht : blk.terminator = .fail (.assert none)) :
    StepExits P host I ⟨fr :: rest⟩ s w (.panic 1) := by
  unfold StepExits
  rw [step_atTerm P host h, ht]
  rfl

theorem intrinsic_revertEmpty {result : TypeId} {tyArgs : Array TypeId} (hs : (scalarArgs P host false #[] #[] :
    InterpM Env World (Array TypeId × Array Value)) = pure (#[], #[])) :
    (intrinsic P host (.builtin .RevertEmpty) #[] result tyArgs #[] : InterpM Env World Value) =
      liftHost (Fe.M.revert .empty) := by
  have hne : ((#[] : Array TypeId).size != (#[] : Array Value).size) = false := rfl
  have h0 : ((#[] : Array TypeId)[0]? <|> some result) = some result := rfl
  unfold intrinsic
  simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_bind, hs, h0, expectSome_some]

theorem intrinsic_panicCode {pty t result : TypeId} {tyArgs : Array TypeId} {n : Int} (hsc : scalarTy? P t = true)
    (hs : (scalarArgs P host false #[pty] #[.int n] : InterpM Env World (Array TypeId × Array Value)) =
      pure (#[t], #[.int n])) :
    (intrinsic P host (.builtin .PanicCode) #[pty] result tyArgs #[.int n] : InterpM Env World Value) =
      liftHost (Fe.M.panic (n % (wordMod : Int)).toNat) := by
  have hpeel := peelScalar_scalar (ρ := Env) (σ := World) P (P.types.size + 1) t (.int n) hsc
  have hne : ((#[pty] : Array TypeId).size != (#[Value.int n] : Array Value).size) = false := rfl
  have h0 : (some t <|> some result) = some t := rfl
  unfold intrinsic
  simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_bind, hs, expectSome_some, toWord, hpeel,
    Array.getElem?_singleton, h0]

/-- `define v = call g()` of the builtin `RevertEmpty`: the revert with no data. -/
theorem stepExits_revertEmpty {fr : Frame} {blk : Block} {id v : Nat} {sp : String} {g : FuncId} {f : Func}
    {result : TypeId} {tyArgs : Array TypeId} {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id, .define v (.call sp g #[] #[])⟩) (hg : P.funcs[g]? = some f)
    (hk : f.kind = .intrinsic (.builtin .RevertEmpty) #[] result tyArgs) :
    StepExits P host I ⟨fr :: rest⟩ s w (.revert .empty) := by
  have hsp : Fold.scalarArgsP P #[] #[] = some (#[], #[]) := by
    simp only [Fold.scalarArgsP, List.zip_toArray, List.zip_nil_left, List.mapM_toArray, List.mapM_nil, map_pure,
      pure_bind, List.map_toArray, List.map_nil]
    rfl
  have hs := Fold.scalarArgsP_eq (ρ := Env) (σ := World) host false hsp
  unfold StepExits
  rw [step_atStmt P host h]
  simp only [execStatement, statementWork, hg, expectSome_some, pure_bind, hk, Array.mapM_empty, hs,
    intrinsic_revertEmpty P host hs]
  simp only [go_map, go_bind, go_liftHost, Fe.M.exec_bind, Fe.M.exec_revert]

/-- `define v = call g(code)` of the builtin `PanicCode`, its parameter's word of a scalar type (`wordTy?`), on the
    integer `n`: the panic of `n`'s word. -/
theorem stepExits_panicCode {fr : Frame} {blk : Block} {id v : Nat} {sp : String} {g : FuncId} {f : Func}
    {pty t result : TypeId} {tyArgs : Array TypeId} {code : Operand} {n : Int} {rest : List Frame} {s : InterpState}
    {w : World} (h : AtStmt fr blk ⟨id, .define v (.call sp g #[code] #[])⟩) (hg : P.funcs[g]? = some f)
    (hk : f.kind = .intrinsic (.builtin .PanicCode) #[pty] result tyArgs) (ht : wordTy? P pty = some t)
    (hc : fr.env[code.value]? = some (some (.int n))) :
    StepExits P host I ⟨fr :: rest⟩ s w (.panic (n % (wordMod : Int)).toNat) := by
  obtain ⟨hsc, hsp⟩ := wordTy?_spec (n := n) ht
  have hs := Fold.scalarArgsP_eq (ρ := Env) (σ := World) host false hsp
  have ha : (#[code].mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[.int n] := by
    rw [Array.mapM_eq_mapM_toList]
    simp only [List.mapM_cons, List.mapM_nil, Frame.value, hc, pure_bind]
    rfl
  unfold StepExits
  rw [step_atStmt P host h]
  simp only [execStatement, statementWork, hg, expectSome_some, pure_bind, hk, ha, hs,
    intrinsic_panicCode P host hsc hs]
  simp only [go_map, go_bind, go_liftHost, Fe.M.exec_bind, Fe.M.exec_panic]

end Steps

/-! ## The checker -/

/-- An N block the checker reads: the one U block `u` that carries it, `bU`; its base, the checker's state every edge
    into it provides; its statements with the U instructions that carry them; its exit, the state after them. -/
structure BlockSh where
  n : BlockId
  u : Nat
  blkN : Block
  bU : HBlock
  base : Abs
  segs : List (Statement × List HStmt)
  exit : Abs

/-- The checker's state at the start of the block, its U block entered (C11a: its base). -/
def headAbs (bs : BlockSh) : Abs := bs.base

/-- The statements of an N block its U block's instructions carry: all of them, but for a block that ends in a
    builtin's halt (`unreachable` against U's `revertWord` or `evm_revert`) all but the last, the builtin's call, which
    U's terminator carries. -/
def carried (blkN : Block) (t : HTerm) : List Statement :=
  match blkN.terminator, t with
  | .unreachable, .revertWord .. | .unreachable, .base (.evmRevert ..) => blkN.statements.toList.dropLast
  | _, _ => blkN.statements.toList

/-- The statements carried are the block's first ones. -/
theorem carried_get {blkN : Block} {t : HTerm} {j : Nat} {st : Statement} (h : (carried blkN t)[j]? = some st) :
    blkN.statements[j]? = some st := by
  unfold carried at h
  split at h
  all_goals first
    | (rw [List.getElem?_dropLast] at h; split at h
       · simpa using h
       · cases h)
    | simpa using h

theorem carried_eq {blkN : Block} {t : HTerm} (h1 : ∀ a b, t ≠ .revertWord a b)
    (h2 : ∀ a l, t ≠ .base (.evmRevert a l)) : carried blkN t = blkN.statements.toList := by
  unfold carried
  split
  · next _ a b _ => exact absurd rfl (h1 a b)
  · next _ a l _ => exact absurd rfl (h2 a l)
  · rfl

/-- A U terminator that goes to a block is no halt's. -/
theorem stepTerm_goto {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State} {t : HTerm} {d : Nat}
    (h : stepTerm I env st t = .goto d) : (∀ a b, t ≠ .revertWord a b) ∧ ∀ a l, t ≠ .base (.evmRevert a l) := by
  refine ⟨fun a b he => ?_, fun a l he => ?_⟩ <;> subst he <;> simp only [stepTerm] at h <;> repeat' (split at h)
  all_goals cases h

/-- The blocks an N terminator leads to, against the U terminator: a `branch` on a U immediate, the side U takes. -/
def termSuccs : Terminator → HTerm → List BlockId
  | .goto t, _ => [t.block]
  | .branch _ t e, .base (.br (.imm _ x) _ _) => [if x != 0 then t.block else e.block]
  | .branch _ t e, _ => [t.block, e.block]
  | _, _ => []

/-- The edge from the block `bs` along `t` to the U block `d`: a block of `blks` reads `t`'s target, carried by `d`,
    its base weaker than `bs`'s exit; `t` passes no argument (C11a). -/
def edgeOk (r : FnRec) (blks : List BlockSh) (bs : BlockSh) (t : Successor) (d : Nat) : Bool :=
  match blks.find? (·.n == t.block) with
  | some bt => bt.u == d && t.args.isEmpty && Abs.le r (headAbs bt) bs.exit
  | none => false

/-- The N condition `c` of a `branch`, in the state `a`: a `bool` (class `.word 1 _`), held as U's operand `o`. -/
def condOk (r : FnRec) (a : Abs) (c : ValueId) (o : Fe.Sonatina.Operand) : Bool :=
  (match a.cls c with
    | some (.word 1 _) => true
    | _ => false) && valIs r c (some o)

/-- No block of U's function `g` ends in `ret` (no function `g`: no run of it). -/
def noRet (U : HModule) (g : String) : Bool :=
  match U.func? g with
  | some f => f.blocks.all fun blk => match blk.term with
    | .base (.ret _) => false
    | _ => true
  | none => true

/-- The U instructions end with a call of a function `noRet` says never returns. -/
def endsNoRet (U : HModule) (body : List HStmt) : Bool :=
  match body.getLast? with
  | some i => match i.inst with
    | .base (.call g _) => noRet U g
    | _ => false
  | none => false

/-- `Panic(uint256)`'s selector. -/
def panicSel : Nat := 0x4e487b71

/-- The function `g` is the builtin `name`, of parameter types `ps` accepts. -/
def builtinIs (P : Program) (g : FuncId) (name : Builtin) (ps : Array TypeId → Bool) : Bool :=
  match P.funcs[g]? with
  | some f => match f.kind with
    | .intrinsic (.builtin n) params _ _ => decide (n = name) && ps params
    | _ => false
  | none => false

/-- The block's last statement, when it is a call with no effect argument: the callee and the arguments. -/
def lastCall? (blk : Block) : Option (FuncId × Array Operand) :=
  match blk.statements.back? with
  | some ⟨_, .define _ (.call _ g args effs)⟩ => if effs.isEmpty then some (g, args) else none
  | _ => none

/-- A block that U's terminator ends with a halt of its own (C2's never-return builtins; the builtin's call is carried
    by U's terminator, `carried`):
    - N's last statement calls `PanicCode`, of one parameter whose word is of a scalar type (`wordTy?`), on a code of
      class `.word 256 _`, `unreachable` after it, against U's `revertWord` of `Panic`'s selector and U's operand for the code;
    - N's last statement calls `RevertEmpty`, of no parameter, `unreachable` after it, against U's `evm_revert` of no
      bytes (its length the immediate `0`);
    - N's `fail` of an `assert!` without message, against U's `revertWord` of `Panic`'s selector and `1`. -/
def haltOk (P : Program) (r : FnRec) (bs : BlockSh) : Bool :=
  match bs.blkN.terminator, bs.bU.term, lastCall? bs.blkN with
  | .unreachable, .revertWord (.imm _ sel) o, some (g, args) =>
    sel == panicSel &&
      builtinIs P g .PanicCode (fun ps => match ps.toList with
        | [pty] => (wordTy? P pty).isSome
        | _ => false) &&
      match args.toList with
      | [code] =>
        (match bs.exit.cls code.value with
          | some (.word 256 _) => true
          | _ => false) && valIs r code.value (some o)
      | _ => false
  | .unreachable, .base (.evmRevert (.imm _ _) (.imm _ 0)), some (g, args) =>
    args.isEmpty && builtinIs P g .RevertEmpty (·.isEmpty)
  | .fail (.assert none), .revertWord (.imm _ sel) (.imm _ 1), _ => sel == panicSel
  | _, _, _ => false

/-- The block's terminator against its U block's (see the header). -/
def blkTermOk (P : Program) (U : HModule) (r : FnRec) (blks : List BlockSh) (bs : BlockSh) : Bool :=
  match bs.blkN.terminator, bs.bU.term with
  | .return _, .base (.ret _) => termOk r bs.exit.dN bs.blkN.terminator bs.bU.term
  | .goto t, .base (.jump d) => edgeOk r blks bs t d
  | .branch c t e, .base (.br o nz z) =>
    condOk r bs.exit c.value o &&
      match o with
      | .imm _ x => if x != 0 then edgeOk r blks bs t nz else edgeOk r blks bs e z
      | .var _ => edgeOk r blks bs t nz && edgeOk r blks bs e z
  | .unreachable, .base .unreachable => endsNoRet U bs.bU.body
  | _, _ => haltOk P r bs

/-! ## Soundness -/

theorem edgeOk_spec {r : FnRec} {blks : List BlockSh} {bs : BlockSh} {t : Successor} {d : Nat}
    (h : edgeOk r blks bs t d = true) :
    ∃ bt ∈ blks, bt.n = t.block ∧ bt.u = d ∧ t.args = #[] ∧ Abs.le r (headAbs bt) bs.exit = true := by
  unfold edgeOk at h
  split at h
  · next bt hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at h
    obtain ⟨⟨hu, ha⟩, hle⟩ := h
    exact ⟨bt, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, hu, ha, hle⟩
  · cases h

/-- Only a `ret` returns. -/
theorem stepTerm_ret {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State} {t : HTerm}
    {vals : List Fe.Sonatina.H.Val} (h : stepTerm I env st t = .ret vals) : ∃ ops, t = .base (.ret ops) := by
  cases t with
  | base t =>
    cases t
    case ret ops => exact ⟨ops, rfl⟩
    all_goals
      simp only [stepTerm] at h
      repeat' (split at h)
      all_goals cases h
  | _ =>
    simp only [stepTerm] at h
    repeat' (split at h)
    all_goals cases h

/-- A `.ret` outcome of a function's blocks needs a block of it that ends in `ret`. -/
theorem blocks_ret {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {prev : Option Nat} {id : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut} (h : ExecBlocks S I f env prev id st o) :
    ∀ vals st', o = .ret vals st' → ∃ blk ∈ f.blocks, ∃ ops, blk.term = .base (.ret ops) := by
  refine ExecBlocks.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun f _ _ _ _ o _ => ∀ vals st', o = .ret vals st' → ∃ blk ∈ f.blocks, ∃ ops,
      blk.term = .base (.ret ops))
    (motive_3 := fun _ _ _ _ _ => True)
    ?nil ?step ?exit ?ub ?alloca ?objAlloc ?malloc ?exhausted ?call ?callHalt ?goto ?ret ?halt ?bodyHalt ?mk h
  case goto =>
    intro f env env₁ env₂ prev id dest hs hs₂ blk o hb he hbody ht hr ihb ihr
    exact ihr
  case ret =>
    intro f env env₁ env₂ prev id hs hs₂ blk vals hb he hbody ht ihb vals' st' _
    exact ⟨blk, List.mem_of_find?_eq_some hb, stepTerm_ret ht⟩
  case halt =>
    intro f env env₁ env₂ prev id hs hs₂ blk o hb he hbody ht ihb vals' st' heq
    cases heq
  case bodyHalt =>
    intro f env env₁ prev id hs blk o hb he hbody ihb vals' st' heq
    cases heq
  all_goals intros; trivial

/-- **`noRet_sound`**: a function `noRet` accepts never returns. -/
theorem noRet_sound {S : HSection} {I : ExecutionEnv} {g : String} {vs vals : List Fe.Sonatina.H.Val}
    {st st' : Fe.Sonatina.H.State} (hn : noRet S.module g = true) : ¬ ExecFunc S I g vs st (.ret vals st') := by
  intro h
  cases h with
  | mk hf he hp hr =>
    obtain ⟨blk, hm, ops, ht⟩ := blocks_ret hr _ _ rfl
    unfold noRet at hn
    rw [hf] at hn
    simp only [List.all_eq_true] at hn
    have := hn blk hm
    rw [ht] at this
    cases this

/-- A run of U instructions that goes on runs each call among them to a return. -/
theorem body_callRet {S : HSection} {I : ExecutionEnv} {g : String} {ops : List Fe.Sonatina.Operand} :
    ∀ {l : List HStmt} {env env' : HEnv} {st st' : Fe.Sonatina.H.State},
    ExecBody S I env l st (.cont env' st') → ∀ i ∈ l, i.inst = .base (.call g ops) →
      ∃ vs vals st₁ st₂, ExecFunc S I g vs st₁ (.ret vals st₂)
  | [], _, _, _, _, _, i, hi, _ => absurd hi List.not_mem_nil
  | x :: l, env, env', st, st', h, i, hi, hc => by
    cases h with
    | step hx hb hr =>
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hc] at hx; simp [stepInst] at hx
      · exact body_callRet hr i hi hc
    | alloca hs hn ha hf hb hr =>
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hc] at hs; cases hs
      · exact body_callRet hr i hi hc
    | objAlloc hs hn ha hf hb hr =>
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hc] at hs; cases hs
      · exact body_callRet hr i hi hc
    | malloc hs hv hsc hbud ha hf hb hr =>
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hc] at hs; cases hs
      · exact body_callRet hr i hi hc
    | call hs ha hcall hb hr =>
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [hc] at hs
        cases hs
        exact ⟨_, _, _, _, hcall⟩
      · exact body_callRet hr i hi hc

/-- A U block whose instructions end with a call of a function that never returns never goes on. -/
theorem endsNoRet_sound {S : HSection} {I : ExecutionEnv} {body : List HStmt} {env env' : HEnv}
    {st st' : Fe.Sonatina.H.State} (hn : endsNoRet S.module body = true) :
    ¬ ExecBody S I env body st (.cont env' st') := by
  intro h
  unfold endsNoRet at hn
  split at hn
  · next i hl =>
    split at hn
    · next g ops hi =>
      obtain ⟨vs, vals, st₁, st₂, hf⟩ := body_callRet h i (List.mem_of_getLast? hl) hi
      exact noRet_sound hn hf
    · cases hn
  · cases hn

theorem builtinIs_spec {P : Program} {g : FuncId} {name : Builtin} {ps : Array TypeId → Bool}
    (h : builtinIs P g name ps = true) :
    ∃ f params result tyArgs, P.funcs[g]? = some f ∧ f.kind = .intrinsic (.builtin name) params result tyArgs ∧
      ps params = true := by
  unfold builtinIs at h
  split at h
  · next f hf =>
    split at h
    · next n params result tyArgs hk =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hp⟩ := h
      exact ⟨f, params, result, tyArgs, hf, hk, hp⟩
    · cases h
  · cases h

theorem lastCall?_spec {blk : Block} {g : FuncId} {args : Array Operand} (h : lastCall? blk = some (g, args)) :
    ∃ id v sp, blk.statements.back? = some ⟨id, .define v (.call sp g args #[])⟩ := by
  unfold lastCall? at h
  split at h
  · next id v sp g' args' effs hb =>
    split at h
    · next he =>
      cases h
      exact ⟨id, v, sp, by rw [hb, Array.isEmpty_iff.mp he]⟩
    · cases h
  · cases h

/-- A block `haltOk` accepts ends in U's `revertWord` or `evm_revert`. -/
theorem haltOk_term {P : Program} {r : FnRec} {bs : BlockSh} (h : haltOk P r bs = true) :
    (∃ a b, bs.bU.term = .revertWord a b) ∨ ∃ a l, bs.bU.term = .base (.evmRevert a l) := by
  unfold haltOk at h
  split at h
  · exact .inl ⟨_, _, by assumption⟩
  · exact .inr ⟨_, _, by assumption⟩
  · exact .inl ⟨_, _, by assumption⟩
  · cases h

/-- `Panic(code)`'s revert data: the selector's four bytes, then the code's word. -/
theorem revertWordData_panic (c : Nat) : Fe.Sonatina.H.revertWordData panicSel c = panicData c := by
  unfold Fe.Sonatina.H.revertWordData panicData
  congr 1
  decide +kernel

/-- **`haltOk_sound`**: a block `haltOk` accepts, its frame past the statements U's instructions carry, `Inv` holding
    under its exit: N's next step exits with an exit U's halt matches. -/
theorem haltOk_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {bs : BlockSh} {env : HEnv} {hs : Fe.Sonatina.H.State}
    {o : Fe.Sonatina.H.Outcome} {rest : List Frame} {w : World} (hh : haltOk P r bs = true)
    (ht : stepTerm I env hs bs.bU.term = .halt o) (hinv : Inv G s base P b r fr env bs.exit)
    (hbl : b.blocks[fr.block]? = some bs.blkN) (hseg : bs.segs.map (·.1) = carried bs.blkN bs.bU.term)
    (hst : fr.stmt = bs.segs.length) :
    ∃ e, StepExits P host I ⟨fr :: rest⟩ s w e ∧ OutMatches o e := by
  have hlen : fr.stmt = (carried bs.blkN bs.bU.term).length := by
    rw [hst, ← List.length_map (f := (·.1)), hseg]
  have hblock : fr.body.blocks[fr.block]? = some bs.blkN := hinv.body ▸ hbl
  have hflags : NoFlags fr.body := hinv.body ▸ hinv.flags
  unfold haltOk at hh
  split at hh
  · next bits sel op g args hN hU hL =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨⟨rfl, hbi⟩, hc⟩ := hh
    obtain ⟨id, v, sp, hb⟩ := lastCall?_spec hL
    obtain ⟨f, ps, result, tyArgs, hf, hk, hps⟩ := builtinIs_spec hbi
    split at hps
    · next pty hpl =>
      have hps' : ps = #[pty] := Array.toList_inj.mp (by simpa using hpl)
      subst hps'
      obtain ⟨wt, hwt⟩ := Option.isSome_iff_exists.mp hps
      split at hc
      · next code hal =>
        have has : args = #[code] := Array.toList_inj.mp (by simpa using hal)
        subst has
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hcls, hval⟩ := hc
        split at hcls
        · next sg hcl =>
          obtain ⟨x, hx, hrel⟩ := hinv.vals _ _ hcl
          rw [valIs_eq hval, Option.bind_some] at hrel
          rcases valRel_word_cases hrel with ⟨n, rfl, hev, -, -⟩ | ⟨c, -, -, h1⟩
          · have hat : AtStmt fr bs.blkN ⟨id, .define v (.call sp g #[code] #[])⟩ := by
              refine ⟨hflags, hblock, ?_, hinv.work⟩
              rw [hlen]
              unfold carried
              rw [hN, hU]
              simpa [Array.back?_eq_getElem?] using hb
            rw [hU] at ht
            simp only [stepTerm] at ht
            rw [hev] at ht
            simp only [evalOp, Fe.Sonatina.H.Val.isScalar, Bool.and_self, ↓reduceIte, TRes.halt.injEq] at ht
            refine ⟨_, stepExits_panicCode P host I hat hf hk hwt hx, _, ht.symm, ?_⟩
            simp only [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Sem.IntTy.pattern]
            rw [revertWordData_panic]
            exact .panic _
          · cases h1
        · cases hcls
      · cases hc
    · cases hps
  · next a0 a1 a2 g args hN hU hL =>
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hh
    obtain ⟨rfl, hbi⟩ := hh
    obtain ⟨id, v, sp, hb⟩ := lastCall?_spec hL
    obtain ⟨f, ps, result, tyArgs, hf, hk, hps⟩ := builtinIs_spec hbi
    simp only [Array.isEmpty_iff] at hps
    subst hps
    have hat : AtStmt fr bs.blkN ⟨id, .define v (.call sp g #[] #[])⟩ := by
      refine ⟨hflags, hblock, ?_, hinv.work⟩
      rw [hlen]
      unfold carried
      rw [hN, hU]
      simpa [Array.back?_eq_getElem?] using hb
    rw [hU] at ht
    simp only [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Bool.and_self, ↓reduceIte, Fe.Sonatina.H.State.word,
      Fe.Sonatina.H.Val.word, Fe.Sonatina.H.State.range, Fe.Sonatina.H.State.readBytes, Fe.Sonatina.H.State.cells,
      List.mapM_nil, Option.pure_def, Option.map_some, TRes.halt.injEq] at ht
    refine ⟨_, stepExits_revertEmpty P host I hat hf hk, _, ht.symm, ?_⟩
    exact .revert _
  · next bits sel b1 hN hU =>
    simp only [beq_iff_eq] at hh
    subst hh
    have hat : AtTerm fr bs.blkN := by
      refine ⟨hflags, hblock, ?_, hinv.work⟩
      rw [hlen]
      unfold carried
      rw [hN]
      simp
    rw [hU] at ht
    simp only [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Bool.and_self, ↓reduceIte, TRes.halt.injEq] at ht
    refine ⟨_, stepExits_fail P host I hat hN, _, ht.symm, ?_⟩
    simp only [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
    rw [revertWordData_panic]
    exact .panic _
  · cases hh

/-- The edge a block's U terminator takes, when it goes to a block: N takes the edge to the block of `blks` it is
    carried by, in one step, and `Inv` holds there under the block's state at its start. -/
theorem term_goto {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {U : HModule} {blks : List BlockSh} {bs : BlockSh}
    {hs : Fe.Sonatina.H.State} {dest : Nat} {rest : List Frame} {w : World}
    (htok : blkTermOk P U r blks bs = true)
    (hblks : ∀ bt ∈ blks, b.blocks[bt.n]? = some bt.blkN ∧ bt.blkN.params = #[])
    (hat : AtTerm fr bs.blkN) (hinv : Inv G s base P b r fr env bs.exit)
    (ht : stepTerm I env hs bs.bU.term = .goto dest) :
    ∃ bt ∈ blks, dest = bt.u ∧ StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.jumpTo bt.n :: rest⟩ s w ∧
      Inv G s base P b r (fr.jumpTo bt.n) env (headAbs bt) := by
  have hfb := hinv.body
  unfold blkTermOk at htok
  split at htok
  · next hU =>
    rw [hU] at ht
    simp only [stepTerm] at ht
    split at ht <;> cases ht
  · next t d hN hU =>
    rw [hU] at ht
    simp only [stepTerm, TRes.goto.injEq] at ht
    subst ht
    obtain ⟨bt, hbt, hn, hu, ha, hle⟩ := edgeOk_spec htok
    obtain ⟨hbl, hp⟩ := hblks bt hbt
    refine ⟨bt, hbt, hu.symm, ?_, (hinv.jumpTo bt.n).weaken hle⟩
    rw [hn]
    exact stepTo_goto P host I hat hN (by rw [hfb, ← hn]; exact hbl) hp ha
  · next c t e o nz z hN hU =>
    simp only [condOk, Bool.and_eq_true] at htok
    obtain ⟨⟨hcls, hval⟩, hedges⟩ := htok
    split at hcls
    · next sg hc =>
      obtain ⟨x, hx, hr⟩ := hinv.vals _ _ hc
      rw [valIs_eq hval, Option.bind_some] at hr
      rcases valRel_word_cases hr with ⟨n, -, -, h1, -⟩ | ⟨bb, rfl, hev, -⟩
      · exact absurd rfl h1
      · rw [hU] at ht
        simp only [stepTerm, hev] at ht
        have hd : dest = if bb then nz else z := by
          cases bb <;> simp_all [Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
        have hedge : edgeOk r blks bs (if bb then t else e) (if bb then nz else z) = true := by
          cases o with
          | imm bits x0 =>
            simp only [evalOp, Option.some.injEq, Fe.Sonatina.H.Val.int.injEq] at hev
            obtain ⟨-, rfl⟩ := hev
            cases bb <;> simpa using hedges
          | var k =>
            simp only [Bool.and_eq_true] at hedges
            cases bb <;> simp [hedges.1, hedges.2]
        obtain ⟨bt, hbt, hn, hu, ha, hle⟩ := edgeOk_spec hedge
        obtain ⟨hbl, hp⟩ := hblks bt hbt
        refine ⟨bt, hbt, hd.trans hu.symm, ?_, (hinv.jumpTo bt.n).weaken hle⟩
        rw [hn]
        exact stepTo_branch P host I hat hN hx (by rw [hfb, ← hn]; exact hbl) hp ha
    · cases hcls
  · next hU =>
    rw [hU] at ht
    simp only [stepTerm] at ht
    cases ht
  · obtain ⟨h1, h2⟩ := stepTerm_goto ht
    rcases haltOk_term htok with ⟨a, b', hU⟩ | ⟨a, l, hU⟩
    · exact absurd hU (h1 a b')
    · exact absurd hU (h2 a l)

/-- A block whose U terminator returns: a `return` against `ret`, which A6's `termOk` accepts. -/
theorem term_ret {P : Program} {U : HModule} {r : FnRec} {blks : List BlockSh} {bs : BlockSh} {I : ExecutionEnv}
    {env : HEnv} {hs : Fe.Sonatina.H.State} {vals : List Fe.Sonatina.H.Val} (htok : blkTermOk P U r blks bs = true)
    (ht : stepTerm I env hs bs.bU.term = .ret vals) :
    termOk r bs.exit.dN bs.blkN.terminator bs.bU.term = true := by
  obtain ⟨ops, hU⟩ := stepTerm_ret ht
  have hh : haltOk P r bs = false := by
    cases hh : haltOk P r bs
    · rfl
    · rcases haltOk_term hh with ⟨a, b, h⟩ | ⟨a, l, h⟩ <;> rw [hU] at h <;> cases h
  unfold blkTermOk at htok
  rw [hU] at htok ⊢
  split at htok
  · exact htok
  all_goals first | cases htok | simp_all

/-- A block whose U terminator halts after its instructions went on: one `haltOk` accepts (a block U ends by calling a
    function with no `ret` never goes on), its frame past the statements U's instructions carry.  N's next step exits
    with an exit the halt matches. -/
theorem term_halt {P : Program} {host : Fe.Host.Host Env World} {S : HSection} {I : ExecutionEnv} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {blks : List BlockSh} {bs : BlockSh}
    {env env₂ : HEnv} {hs hs₂ : Fe.Sonatina.H.State} {o : Fe.Sonatina.H.Outcome} {rest : List Frame} {w : World}
    (htok : blkTermOk P S.module r blks bs = true) (hbody : ExecBody S I env bs.bU.body hs (.cont env₂ hs₂))
    (ht : stepTerm I env₂ hs₂ bs.bU.term = .halt o) (hinv : Inv G s base P b r fr env₂ bs.exit)
    (hbl : b.blocks[fr.block]? = some bs.blkN) (hseg : bs.segs.map (·.1) = carried bs.blkN bs.bU.term)
    (hst : fr.stmt = bs.segs.length) :
    ∃ e, StepExits P host I ⟨fr :: rest⟩ s w e ∧ OutMatches o e := by
  unfold blkTermOk at htok
  split at htok
  · next hU =>
    rw [hU] at ht
    simp only [stepTerm] at ht
    split at ht <;> cases ht
  · next hU =>
    rw [hU] at ht
    simp only [stepTerm] at ht
    cases ht
  · next hU =>
    rw [hU] at ht
    simp only [stepTerm] at ht
    repeat' (split at ht)
    all_goals cases ht
  · exact (endsNoRet_sound htok hbody).elim
  · exact haltOk_sound htok ht hinv hbl hseg hst

end Fe.Link2
