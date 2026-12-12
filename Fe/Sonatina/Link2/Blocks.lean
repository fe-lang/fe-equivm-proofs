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
    values and roots read are among those it binds); `a`'s slots known in `a'`. -/
def Abs.le (r : FnRec) (a a' : Abs) : Bool :=
  a.dN.all (fun p => a'.cls p.1 == a.cls p.1) &&
    a.dN.all (fun p => match r.val p.1 with
      | some (.var k) => a.dU.contains k
      | _ => true) &&
    (rootVars r a.slots).all a.dU.contains && SlotAbs.le a.slots a'.slots

/-- `Inv` under a state gives `Inv` under a weaker one. -/
theorem Inv.weaken {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a a' : Abs} (h : Inv G s base P b r fr env a') (hle : Abs.le r a a' = true) :
    Inv G s base P b r fr env a := by
  simp only [Abs.le, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem] at hle
  obtain ⟨⟨⟨hcls, hrho⟩, hvars⟩, hsl⟩ := hle
  refine ⟨h.work, h.pending, h.borrows, h.sessions, fun v c hc => ?_, fun v c hc k hk => ?_, h.roots.weaken hsl,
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

/-- `Inv` after a jump that passes no argument. -/
theorem Inv.jumpTo {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} (h : Inv G s base P b r fr env a) (j : BlockId) : Inv G s base P b r (fr.jumpTo j) env a :=
  ⟨rfl, h.pending, h.borrows, h.sessions, h.vals, h.rho, h.roots.jump, h.varsIn, h.body, h.flags, h.envSize,
    h.baseLe⟩

/-- A frame past its block's statements, with no work: its step runs the block's terminator. -/
structure AtTerm (fr : Frame) (blk : Block) : Prop where
  flags : NoFlags fr.body
  block : fr.body.blocks[fr.block]? = some blk
  stmt : blk.statements[fr.stmt]? = none
  work : fr.work = []

/-- The frame after a jump to block `j` binding parameters `ps` to values `vs`: at `j`'s first statement, with no
    work. -/
def _root_.Fe.Sem.Frame.jumpArgs (fr : Frame) (j : BlockId) (ps : List ValueId) (vs : List Value) : Frame :=
  { (ps.zip vs).foldl (fun fr (p, v) => fr.setVal p v) fr with block := j, stmt := 0, work := [] }

@[simp] theorem jumpArgs_block (fr : Frame) (j : BlockId) (ps : List ValueId) (vs : List Value) :
    (fr.jumpArgs j ps vs).block = j := rfl
@[simp] theorem jumpArgs_stmt (fr : Frame) (j : BlockId) (ps : List ValueId) (vs : List Value) :
    (fr.jumpArgs j ps vs).stmt = 0 := rfl
@[simp] theorem jumpArgs_work (fr : Frame) (j : BlockId) (ps : List ValueId) (vs : List Value) :
    (fr.jumpArgs j ps vs).work = [] := rfl

private theorem foldl_setVal_inv {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec}
    {env : HEnv} {slots : SlotAbs} :
    ∀ (l : List (ValueId × Value)) (fr : Frame),
      fr.body = b → RootsInv G s base P b r fr slots env →
      let fr' := l.foldl (fun fr (p, v) => fr.setVal p v) fr
      fr'.body = b ∧ fr'.pending = fr.pending ∧ fr'.borrows = fr.borrows ∧ fr'.sessions = fr.sessions ∧
        fr'.env.size = fr.env.size ∧ RootsInv G s base P b r fr' slots env
  | [], fr, hb, hr => ⟨hb, rfl, rfl, rfl, rfl, hr⟩
  | (p, v) :: l, fr, hb, hr => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := foldl_setVal_inv l (fr.setVal p v) hb (hr.setVal hb)
    exact ⟨h1, h2, h3, h4, by simpa [setVal_env_size] using h5, h6⟩

private theorem foldl_setVal_env_ne {u : ValueId} :
    ∀ (l : List (ValueId × Value)) (fr : Frame), u ∉ l.map (·.1) →
      (l.foldl (fun fr (p, v) => fr.setVal p v) fr).env[u]? = fr.env[u]?
  | [], _, _ => rfl
  | (p, v) :: l, fr, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.foldl_cons]
    rw [foldl_setVal_env_ne l _ h.2, setVal_env_ne h.1]

private theorem foldl_setVal_env_get {v : ValueId} {x : Value} :
    ∀ (l : List (ValueId × Value)) (fr : Frame),
      (l.map (·.1)).Nodup → (v, x) ∈ l → (∀ p ∈ l, p.1 < fr.env.size) →
      (l.foldl (fun fr (p, v) => fr.setVal p v) fr).env[v]? = some (some x)
  | [], _, _, hm, _ => absurd hm List.not_mem_nil
  | (p, y) :: l, fr, hnd, hm, hbd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with heq | hm
    · cases heq
      rw [foldl_setVal_env_ne l _ hnd.1, setVal_env_self (hbd (v, x) List.mem_cons_self)]
    · exact foldl_setVal_env_get l _ hnd.2 hm (fun q hq => by
        rw [setVal_env_size]
        exact hbd q (List.mem_cons_of_mem _ hq))

private theorem list_mapM_value_eq {ρ σ : Type} {fr : Frame} :
    ∀ (ops : List Operand) (vs : List Value),
      ops.length = vs.length →
      (∀ (j : Nat) (o : Operand) (v : Value), ops[j]? = some o → vs[j]? = some v →
        fr.env[o.value]? = some (some v)) →
      (ops.mapM (fun o => (fr.value o.value : InterpM ρ σ Value))) = pure vs
  | [], [], _, _ => rfl
  | o :: ops, v :: vs, hlen, ha => by
    have ho : (fr.value o.value : InterpM ρ σ Value) = pure v := by
      simp [Frame.value, ha 0 o v rfl rfl]
    have hrest := list_mapM_value_eq (ρ := ρ) (σ := σ) ops vs (by simpa using hlen)
      (fun j o' v' ho' hv' => ha (j + 1) o' v' (by simpa using ho') (by simpa using hv'))
    simp [ho, hrest]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

/-- `jump` to a block binding `blkT.params` to `t.args` evaluated in `fr.env`. -/
theorem jump_eq {ρ σ : Type} {fr : Frame} {t : Successor} {blkT : Block} {vs : List Value} (hf : NoFlags fr.body)
    (hT : fr.body.blocks[t.block]? = some blkT) (hsz : blkT.params.size = t.args.size)
    (hpb : ∀ v ∈ blkT.params, v < fr.env.size) (hvs : vs.length = t.args.size)
    (ha : ∀ (j : Nat) (o : Operand) (v : Value), t.args[j]? = some o → vs[j]? = some v →
      fr.env[o.value]? = some (some v)) :
    (jump fr t : InterpM ρ σ Frame) = pure (fr.jumpArgs t.block blkT.params.toList vs) := by
  unfold jump
  have hne : (blkT.params.size != t.args.size) = false := by simp [hsz]
  have hm : (t.args.mapM (fun o => (fr.value o.value : InterpM ρ σ Value))) = pure vs.toArray := by
    rw [Array.mapM_eq_mapM_toList, list_mapM_value_eq t.args.toList vs (by simpa using hvs.symm)
      (fun j o v ho hv => ha j o v (by simpa using ho) hv), map_pure]
  have hfold : ((blkT.params.zip vs.toArray).foldlM (init := fr) fun fr (param, arg) =>
      (fr.define param arg : InterpM ρ σ Frame)) =
      pure ((blkT.params.toList.zip vs).foldl (fun fr (p, v) => fr.setVal p v) fr) := by
    rw [← Array.foldlM_toList, Array.toList_zip, List.toList_toArray]
    have hinv : ∀ (l : List (ValueId × Value)) (g : Frame),
        (∀ p ∈ l, p.1 < g.env.size) →
        l.foldlM (fun fr (param, arg) => (fr.define param arg : InterpM ρ σ Frame)) g =
          pure (l.foldl (fun fr (p, v) => fr.setVal p v) g) := by
      intro l
      induction l with
      | nil => intro g _; rfl
      | cons hd tl ih =>
        intro g hbd
        rcases hd with ⟨p, v⟩
        have hhd : (g.define p v : InterpM ρ σ Frame) = pure (g.setVal p v) :=
          define_eq (hbd (p, v) List.mem_cons_self)
        simp only [List.foldlM_cons, List.foldl_cons]
        rw [hhd, pure_bind]
        exact ih (g.setVal p v) (fun q hq => by rw [setVal_env_size]; exact hbd q (List.mem_cons_of_mem _ hq))
    apply hinv
    intro p hp
    exact hpb p.1 (by simpa using (List.of_mem_zip hp).1)
  have hbody : ((blkT.params.toList.zip vs).foldl (fun fr (p, v) => fr.setVal p v) fr).body = fr.body := by
    suffices ∀ (l : List (ValueId × Value)) (g : Frame),
        (l.foldl (fun fr (p, v) => fr.setVal p v) g).body = g.body from this _ fr
    intro l
    induction l with
    | nil => intro _; rfl
    | cons hd tl ih => intro g; simp only [List.foldl_cons, ih, setVal_body]
  simp only [hT, expectSome_some, pure_bind, hne, Bool.false_eq_true, ite_false, hm, hfold]
  exact applyFlags_eq (fr := { (blkT.params.toList.zip vs).foldl (fun fr (p, v) => fr.setVal p v) fr with
    block := t.block, stmt := 0, work := [] }) (by simpa [hbody] using hf) _

section Steps

variable (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv)

theorem step_atTerm {fr : Frame} {blk : Block} {rest : List Frame} (h : AtTerm fr blk) :
    (Sem.step P host ⟨fr :: rest⟩ : InterpM Env World (Machine ⊕ Value)) =
      execTerminator P host ⟨fr :: rest⟩ fr rest blk.terminator := by
  simp only [Sem.step, h.block, expectSome_some, pure_bind, h.work, h.stmt, applyFlags_eq h.flags]

/-- `goto t`, binding `blkT.params` to `t.args` evaluated in `fr.env`: one step. -/
theorem stepTo_goto {fr : Frame} {blk blkT : Block} {t : Successor} {vs : List Value} {rest : List Frame}
    {s : InterpState} {w : World} (h : AtTerm fr blk) (ht : blk.terminator = .goto t)
    (hT : fr.body.blocks[t.block]? = some blkT) (hsz : blkT.params.size = t.args.size)
    (hpb : ∀ v ∈ blkT.params, v < fr.env.size) (hvs : vs.length = t.args.size)
    (ha : ∀ (j : Nat) (o : Operand) (v : Value), t.args[j]? = some o → vs[j]? = some v →
      fr.env[o.value]? = some (some v)) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.jumpArgs t.block blkT.params.toList vs :: rest⟩ s w := by
  unfold StepTo
  rw [step_atTerm P host h, ht]
  simp only [execTerminator, jump_eq h.flags hT hsz hpb hvs ha, pure_bind]
  rfl

/-- `branch c t e` on the `bool` `bb`, binding `blkT.params` to the chosen target's `args`: one step. -/
theorem stepTo_branch {fr : Frame} {blk blkT : Block} {c : Operand} {t e : Successor} {bb : Bool} {vs : List Value}
    {rest : List Frame} {s : InterpState} {w : World} (h : AtTerm fr blk) (ht : blk.terminator = .branch c t e)
    (hc : fr.env[c.value]? = some (some (.bool bb))) (hT : fr.body.blocks[(if bb then t else e).block]? = some blkT)
    (hsz : blkT.params.size = (if bb then t else e).args.size)
    (hpb : ∀ v ∈ blkT.params, v < fr.env.size) (hvs : vs.length = (if bb then t else e).args.size)
    (ha : ∀ (j : Nat) (o : Operand) (v : Value), (if bb then t else e).args[j]? = some o → vs[j]? = some v →
      fr.env[o.value]? = some (some v)) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.jumpArgs (if bb then t else e).block blkT.params.toList vs :: rest⟩ s w := by
  unfold StepTo
  rw [step_atTerm P host h, ht]
  simp only [execTerminator, Frame.value, hc, pure_bind, jump_eq h.flags hT hsz hpb hvs ha]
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

/-- `define v = call g(x)` of the builtin `ReturnWord`, its parameter's word of a scalar type (`wordTy?`), on the
    integer `n`, the frame holding no lane copy and over quiet frames (no work of theirs unwinds): the step to the
    frame's store-backs (none) and the unwind of `n`'s 32 bytes. -/
theorem stepTo_returnWord {fr : Frame} {blk : Block} {id v : Nat} {sp : String} {g : FuncId} {f : Func}
    {pty t result : TypeId} {tyArgs : Array TypeId} {x : Operand} {n : Int} {rest : List Frame} {s : InterpState}
    {w : World} (h : AtStmt fr blk ⟨id, .define v (.call sp g #[x] #[])⟩) (hg : P.funcs[g]? = some f)
    (hk : f.kind = .intrinsic (.builtin .ReturnWord) #[pty] result tyArgs) (ht : wordTy? P pty = some t)
    (hx : fr.env[x.value]? = some (some (.int n))) (hc : frameCopies fr = #[]) (hq : Quiet rest) :
    StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.storeBacks [], .unwind (.inr (natBytes (n % (wordMod : Int)).toNat 32)) none] } :: rest⟩
      s w := by
  obtain ⟨hsc, hsp⟩ := wordTy?_spec (n := n) ht
  have hs := Fold.scalarArgsP_eq (ρ := Env) (σ := World) host false hsp
  have hpeel := peelScalar_scalar (ρ := Env) (σ := World) P (P.types.size + 1) t (.int n) hsc
  unfold StepTo
  rw [step_atStmt P host h]
  simp only [execStatement, statementWork, hg, expectSome_some, pure_bind, hk, mapM_value_one hx, hs,
    Array.getElem?_singleton, ↓reduceIte, toWord, hpeel, heldCopies_empty fr hc]
  split
  · next hany =>
    exfalso
    obtain ⟨c, hc', hw⟩ := List.any_eq_true.mp hany
    rcases List.mem_cons.mp hc' with rfl | hc'
    · rw [h.work] at hw
      simp at hw
    · rw [(hq c hc').1] at hw
      simp at hw
  · rfl

/-- A frame whose next work item stores nothing back: the step past it. -/
theorem stepTo_storeBacksNil {fr : Frame} {blk : Block} {items : List Item} {rest : List Frame} {s : InterpState}
    {w : World} (hb : fr.body.blocks[fr.block]? = some blk) :
    StepTo P host I ⟨{ fr with work := .storeBacks [] :: items } :: rest⟩ s w ⟨{ fr with work := items } :: rest⟩ s w := by
  unfold StepTo
  simp only [Sem.step, hb, expectSome_some, pure_bind, stepWork]
  rfl

/-- The unwind of a successful halt with `data` through quiet caller frames (`Quiet`): steps to the outermost frame's,
    which stops with `data`. -/
theorem steps_unwind {data : ByteArray} {s : InterpState} {w : World} :
    ∀ {rest : List Frame} {fr : Frame}, Quiet rest → (fr.body.blocks[fr.block]?).isSome = true →
      ∃ m, Steps P host I ⟨{ fr with work := [.unwind (.inr data) none] } :: rest⟩ s w m s w ∧
        StepExits P host I m s w (.stop data w)
  | [], fr, _, hb => by
    obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hb
    refine ⟨_, .refl _ _ _, ?_⟩
    unfold StepExits
    simp only [Sem.step, hblk, expectSome_some, pure_bind, stepWork, halt]
    simp [go_liftHost, Fe.M.exec_stop]
  | c :: rest, fr, hq, hb => by
    obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨-, hcc, hcb⟩ := hq c List.mem_cons_self
    obtain ⟨cblk, hcblk⟩ := Option.isSome_iff_exists.mp hcb
    obtain ⟨m, hst, hx⟩ := steps_unwind (rest := rest) (fr := { c with pending := none })
      (fun c' hc' => hq c' (List.mem_cons_of_mem _ hc')) hcb
    refine ⟨m, .step ?_ (.step (stepTo_storeBacksNil P host I
      (fr := { c with work := [.storeBacks [], .unwind (.inr data) none], pending := none })
      (items := [.unwind (.inr data) none]) hcblk) hst), hx⟩
    unfold StepTo
    simp only [Sem.step, hblk, expectSome_some, pure_bind, stepWork, heldCopies_empty c hcc]
    rfl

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
    builtin's halt (`unreachable` against U's `revertWord`, `evm_revert` or `evm_return_word`) all but the last, the
    builtin's call, which U's terminator carries. -/
def carried (blkN : Block) (t : HTerm) : List Statement :=
  match blkN.terminator, t with
  | .unreachable, .revertWord .. | .unreachable, .base (.evmRevert ..) | .unreachable, .returnWord _ =>
    blkN.statements.toList.dropLast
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
    (h2 : ∀ a l, t ≠ .base (.evmRevert a l)) (h3 : ∀ o, t ≠ .returnWord o) :
    carried blkN t = blkN.statements.toList := by
  unfold carried
  split
  · next _ a b _ => exact absurd rfl (h1 a b)
  · next _ a l _ => exact absurd rfl (h2 a l)
  · next _ o _ => exact absurd rfl (h3 o)
  · rfl

/-- A U terminator that goes to a block is no halt's. -/
theorem stepTerm_goto {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State} {t : HTerm} {d : Nat}
    (h : stepTerm I env st t = .goto d) :
    (∀ a b, t ≠ .revertWord a b) ∧ (∀ a l, t ≠ .base (.evmRevert a l)) ∧ ∀ o, t ≠ .returnWord o := by
  refine ⟨fun a b he => ?_, fun a l he => ?_, fun o he => ?_⟩ <;> subst he <;> simp only [stepTerm] at h <;>
    repeat' (split at h)
  all_goals cases h

/-- The blocks an N terminator leads to, against the U terminator: a `branch` on a U immediate, the side U takes. -/
def termSuccs : Terminator → HTerm → List BlockId
  | .goto t, _ => [t.block]
  | .branch _ t e, .base (.br (.imm _ x) _ _) => [if x != 0 then t.block else e.block]
  | .branch _ t e, _ => [t.block, e.block]
  | _, _ => []

/-- The U phi destinations of `bU`. -/
def phiDsts (bU : HBlock) : List Nat := bU.phis.map (·.dst)

/-- The promoted slot roots carried by `bU`'s phis according to `r`. -/
def phiSlotRoots (r : FnRec) (bU : HBlock) : List RootId :=
  (bU.phis.zipIdx).filterMap fun (_, idx) =>
    match r.phis.lookup (bU.id, idx) with
    | some (.slot root) => some root
    | _ => none

/-- The state at `bs`'s entry before its block parameters and U phis are bound. -/
def preAbs (r : FnRec) (bs : BlockSh) : Abs :=
  let ps := bs.blkN.params.toList
  let dsts := phiDsts bs.bU
  let sroots := phiSlotRoots r bs.bU
  ⟨bs.base.dN.filter fun p => !ps.contains p.1,
    bs.base.dU.filter fun k => !dsts.contains k,
    ⟨bs.base.slots.slots.filter fun e => !sroots.contains e.1⟩⟩

/-- Check `bU`'s phis and `blkN`'s parameters against `r.phis` and `base`:
    - `blkN.params` are distinct and in bounds of `b.values`;
    - `bU.phis` destinations are distinct, slot phi roots are distinct, and `base.slots` is closed in `base.dU`;
    - every U phi `(u, idx)` maps via `r.phis` to either `.blockParam n param` (carrying `v = blkN.params[param]` as
      `.var phi.dst` with a class in `base`) or `.slot root` (carrying a promoted slot with a cell-free class in
      `base.slots` as `.var phi.dst`); `PhiSrc.built` is refused;
    - every N block parameter `v` is either carried by a `.blockParam` phi or erased (`r.val v = none`, class `.erased`
      in `base`). -/
def blockPhisOk (b : Body) (r : FnRec) (n : BlockId) (u : Nat) (blkN : Block) (bU : HBlock) (base : Abs) : Bool :=
  bU.id == u &&
  decide blkN.params.toList.Nodup &&
  blkN.params.all (· < b.values.size) &&
  decide (phiDsts bU).Nodup &&
  decide (phiSlotRoots r bU).Nodup &&
  (rootVars r base.slots).all base.dU.contains &&
  (bU.phis.zipIdx).all (fun (phi, idx) =>
    match r.phis.lookup (u, idx) with
    | some (.blockParam blk param) =>
      blk == n &&
      match blkN.params[param]? with
      | some v => valIs r v (some (.var phi.dst)) && (base.cls v).isSome && base.dU.contains phi.dst
      | none => false
    | some (.slot root) =>
      ssaSlot b r root && base.dU.contains phi.dst &&
      match base.slots.slots.lookup root with
      | some (.var k, c) => k == phi.dst && c.cellFree
      | _ => false
    | _ => false) &&
  (blkN.params.toList.zipIdx).all (fun (v, param) =>
    (bU.phis.zipIdx).any (fun (_, idx) => r.phis.lookup (u, idx) == some (.blockParam n param)) ||
      ((r.val v).isNone && base.cls v == some .erased))

/-- The edge from the block `bs` along `t` to the U block `d`: a block `bt` of `blks` reads `t`'s target, carried by
    `d`, `preAbs r bt` is weaker than `bs.exit`, `t.args` matches `bt.blkN.params` in count and classes, and every U
    phi of `bt.bU` has an incoming operand for `bs.u` matching the edge's argument (`blockParam`) or source slot state
    (`slot`). -/
def edgeOk (r : FnRec) (blks : List BlockSh) (bs : BlockSh) (t : Successor) (d : Nat) : Bool :=
  match blks.find? (·.n == t.block) with
  | some bt =>
    bt.u == d &&
    bt.blkN.params.size == t.args.size &&
    Abs.le r (preAbs r bt) bs.exit &&
    (bt.blkN.params.toList.zip t.args.toList).all (fun (v, arg) =>
      match bt.base.cls v with
      | some c => bs.exit.cls arg.value == some c
      | none => false) &&
    (bt.bU.phis.zipIdx).all (fun (phi, idx) =>
      match phi.incoming.find? (·.2 == bs.u), r.phis.lookup (bt.u, idx) with
      | some (oInc, _), some (.blockParam blk param) =>
        blk == bt.n &&
        match t.args[param]? with
        | some arg => valIs r arg.value (some oInc)
        | none => false
      | some (oInc, _), some (.slot root) =>
        match bt.base.slots.slots.lookup root, bs.exit.slots.slots.lookup root with
        | some (_, c), some (oSrc, cSrc) => opEq oSrc oInc && decide (cSrc = c)
        | _, _ => false
      | _, _ => false)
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

/-- A block that U's terminator ends with the successful halt of the builtin `ReturnWord`: N's last statement calls
    it, of one parameter whose word is of a scalar type (`wordTy?`), on `x` of class `.word 256 _`, `unreachable`
    after it, against U's `evm_return_word` of U's operand for `x` (the call is carried by U's terminator,
    `carried`). -/
def stopOk (P : Program) (r : FnRec) (bs : BlockSh) : Bool :=
  match bs.blkN.terminator, bs.bU.term, lastCall? bs.blkN with
  | .unreachable, .returnWord o, some (g, args) =>
    builtinIs P g .ReturnWord (fun ps => match ps.toList with
      | [pty] => (wordTy? P pty).isSome
      | _ => false) &&
      match args.toList with
      | [x] =>
        (match bs.exit.cls x.value with
          | some (.word 256 _) => true
          | _ => false) && valIs r x.value (some o)
      | _ => false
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
  | _, _ => haltOk P r bs || stopOk P r bs

/-! ## Soundness -/

theorem edgeOk_spec {r : FnRec} {blks : List BlockSh} {bs : BlockSh} {t : Successor} {d : Nat}
    (h : edgeOk r blks bs t d = true) :
    ∃ bt ∈ blks, bt.n = t.block ∧ bt.u = d ∧ bt.blkN.params.size = t.args.size ∧
      Abs.le r (preAbs r bt) bs.exit = true ∧
      (∀ v arg, (v, arg) ∈ bt.blkN.params.toList.zip t.args.toList →
        ∃ c, bt.base.cls v = some c ∧ bs.exit.cls arg.value = some c) ∧
      (∀ phi idx, (phi, idx) ∈ bt.bU.phis.zipIdx →
        (∃ param oInc arg, r.phis.lookup (bt.u, idx) = some (.blockParam bt.n param) ∧
          phi.incoming.find? (·.2 == bs.u) = some (oInc, bs.u) ∧
          t.args[param]? = some arg ∧ r.val arg.value = some oInc) ∨
        (∃ root oInc oBt c, r.phis.lookup (bt.u, idx) = some (.slot root) ∧
          phi.incoming.find? (·.2 == bs.u) = some (oInc, bs.u) ∧
          bt.base.slots.slots.lookup root = some (oBt, c) ∧
          bs.exit.slots.slots.lookup root = some (oInc, c))) := by
  unfold edgeOk at h
  split at h
  · next bt hf =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨hu, hsz⟩, hle⟩, hcls⟩, hphis⟩ := h
    refine ⟨bt, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, hu, hsz, hle, ?_, ?_⟩
    · intro v arg hm
      have hc := hcls _ hm
      cases hbv : bt.base.cls v with
      | none => simp [hbv] at hc
      | some c =>
        simp only [hbv, beq_iff_eq] at hc
        exact ⟨c, rfl, hc⟩
    · intro phi idx hm
      have hp := hphis _ hm
      cases hinc : phi.incoming.find? (·.2 == bs.u) with
      | none => simp [hinc] at hp
      | some inc =>
        have heq : inc.2 = bs.u := by simpa using List.find?_some hinc
        cases hsrc : r.phis.lookup (bt.u, idx) with
        | none => simp [hinc, hsrc] at hp
        | some src =>
          cases src with
          | built _ => simp [hinc, hsrc] at hp
          | blockParam blk param =>
            simp only [hinc, hsrc, Bool.and_eq_true, beq_iff_eq] at hp
            obtain ⟨rfl, hp⟩ := hp
            cases harg : t.args[param]? with
            | none => simp [harg] at hp
            | some arg =>
              simp only [harg] at hp
              exact .inl ⟨param, inc.1, arg, rfl, by rw [← heq], harg, valIs_eq hp⟩
          | slot root =>
            simp only [hinc, hsrc] at hp
            cases hbt : bt.base.slots.slots.lookup root with
            | none => simp [hbt] at hp
            | some ebt =>
              rcases ebt with ⟨oBt, c⟩
              cases hbs : bs.exit.slots.slots.lookup root with
              | none => simp [hbt, hbs] at hp
              | some ebs =>
                rcases ebs with ⟨oSrc, cSrc⟩
                simp only [hbt, hbs, Bool.and_eq_true, decide_eq_true_eq] at hp
                obtain ⟨ho, hcEq⟩ := hp
                rw [opEq_eq ho, hcEq] at hbs
                exact .inr ⟨root, inc.1, oBt, c, rfl, by rw [← heq], hbt, hbs⟩
  · cases h

private theorem bindVals_agree {structs : List (String × List Fe.Sonatina.Ty)} :
    ∀ {dsts : List (Nat × Fe.Sonatina.Ty)} {vals : List Fe.Sonatina.H.Val} {env env' : HEnv} {k : Nat},
    Fe.Sonatina.H.bindVals structs env dsts vals = some env' → k ∉ dsts.map (·.1) → env'[k]? = env[k]?
  | dsts, vals, env, env', k, hb, hk => by
    unfold Fe.Sonatina.H.bindVals at hb
    split at hb
    · next hc =>
      cases hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      suffices ∀ (L : List ((Nat × Fe.Sonatina.Ty) × Fe.Sonatina.H.Val)) (e : HEnv),
          k ∉ L.map (·.1.1) → (L.foldl (fun env (d, v) => env.insert d.1 v) e)[k]? = e[k]? by
        apply this
        have hz : (dsts.zip vals).map Prod.fst = dsts := List.map_fst_zip (by omega)
        rwa [show (fun x : (Nat × Fe.Sonatina.Ty) × Fe.Sonatina.H.Val => x.1.1) = Prod.fst ∘ Prod.fst from rfl,
          ← List.map_map, hz]
      intro L
      induction L with
      | nil => intro _ _; rfl
      | cons q L ih =>
        intro e hk'
        simp only [List.map_cons, List.mem_cons, not_or] at hk'
        simp only [List.foldl_cons]
        rw [ih _ hk'.2, insert_ne (Ne.symm hk'.1)]
    · cases hb

private theorem bindVals_get_any {structs : List (String × List Fe.Sonatina.Ty)}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {vals : List Fe.Sonatina.H.Val} {env env' : HEnv}
    (hb : Fe.Sonatina.H.bindVals structs env dsts vals = some env') (hnd : (dsts.map (·.1)).Nodup)
    {j k : Nat} {ty : Fe.Sonatina.Ty} {x : Fe.Sonatina.H.Val} (hj : dsts[j]? = some (k, ty))
    (hx : vals[j]? = some x) : env'[k]? = some x := by
  unfold Fe.Sonatina.H.bindVals at hb
  split at hb
  · next hc =>
    cases hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hlen := hc.1
    suffices ∀ (L : List ((Nat × Fe.Sonatina.Ty) × Fe.Sonatina.H.Val)) (e : HEnv),
        (L.map (·.1.1)).Nodup → ((k, ty), x) ∈ L →
        (L.foldl (fun env (d, v) => env.insert d.1 v) e)[k]? = some x by
      apply this
      · have hz : (dsts.zip vals).map Prod.fst = dsts := List.map_fst_zip (by omega)
        rw [show (fun x : (Nat × Fe.Sonatina.Ty) × Fe.Sonatina.H.Val => x.1.1) = Prod.fst ∘ Prod.fst from rfl,
          ← List.map_map, hz]
        exact hnd
      · exact List.mem_iff_getElem?.mpr ⟨j, by simp [List.getElem?_zip_eq_some, hj, hx]⟩
    intro L
    induction L with
    | nil => intro _ _ h; cases h
    | cons p L ih =>
      intro e hnd' hm
      simp only [List.map_cons, List.nodup_cons] at hnd'
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hm
      · have keep : ∀ (L' : List ((Nat × Fe.Sonatina.Ty) × Fe.Sonatina.H.Val)) (e' : HEnv),
            k ∉ L'.map (·.1.1) → (L'.foldl (fun env (d, v) => env.insert d.1 v) e')[k]? = e'[k]? := by
          intro L'
          induction L' with
          | nil => intro _ _; rfl
          | cons q L' ih' =>
            intro e' hk
            simp only [List.map_cons, List.mem_cons, not_or] at hk
            simp only [List.foldl_cons]
            rw [ih' _ hk.2, insert_ne (Ne.symm hk.1)]
        rw [keep _ _ hnd'.1]
        exact Std.TreeMap.getElem?_insert_self
      · exact ih _ hnd'.2 hm
  · cases hb

private theorem enter_spec {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv} {prev : Nat}
    {bU : HBlock} (he : Fe.Sonatina.H.enter structs env (some prev) bU = some env')
    (hnd : (phiDsts bU).Nodup) :
    (∀ k, k ∉ phiDsts bU → env'[k]? = env[k]?) ∧
    (∀ (idx : Nat) (phi : Fe.Sonatina.Phi), bU.phis[idx]? = some phi →
      ∃ o hv, phi.incoming.find? (·.2 == prev) = some (o, prev) ∧ evalOp env o = some hv ∧
        env'[phi.dst]? = some hv) := by
  unfold Fe.Sonatina.H.enter at he
  simp only [Option.bind_eq_bind, Option.bind_some] at he
  cases hm : bU.phis.mapM (fun (phi : Fe.Sonatina.Phi) =>
      (phi.incoming.find? (·.2 == prev)).bind fun (o, _) => evalOp env o) with
  | none => rw [hm] at he; cases he
  | some vals =>
    rw [hm] at he
    simp only [Option.bind_some] at he
    have hdsts : (bU.phis.map fun phi => (phi.dst, phi.ty)).map (·.1) = phiDsts bU := by
      simp [phiDsts, List.map_map]
    refine ⟨fun k hk => bindVals_agree he (hdsts ▸ hk), fun idx phi hphi => ?_⟩
    obtain ⟨hvlen, hvget⟩ := list_mapM_getElem? (f := fun (phi : Fe.Sonatina.Phi) =>
      (phi.incoming.find? (·.2 == prev)).bind fun (o, _) => evalOp env o) hm
    have hidx := hvget idx
    rw [hphi, Option.bind_some] at hidx
    have hlt : idx < vals.length := by
      rw [hvlen]
      exact (List.getElem?_eq_some_iff.mp hphi).1
    have hv : vals[idx]? = some vals[idx] := List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩
    rw [hv] at hidx
    obtain ⟨⟨oInc, pInc⟩, hinc, hev⟩ := Option.bind_eq_some_iff.mp hidx.symm
    have hpred : pInc = prev := by simpa using List.find?_some hinc
    subst hpred
    refine ⟨oInc, vals[idx], hinc, hev, ?_⟩
    exact bindVals_get_any he (hdsts ▸ hnd) (show (bU.phis.map fun phi => (phi.dst, phi.ty))[idx]? =
      some (phi.dst, phi.ty) by simp [hphi]) hv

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

/-- A block `stopOk` accepts ends in U's `evm_return_word`. -/
theorem stopOk_term {P : Program} {r : FnRec} {bs : BlockSh} (h : stopOk P r bs = true) :
    ∃ o, bs.bU.term = .returnWord o := by
  unfold stopOk at h
  split at h
  · exact ⟨_, by assumption⟩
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

/-- **`stopOk_sound`**: a block `stopOk` accepts, its frame past the statements U's instructions carry, `Inv` holding
    under its exit, over quiet caller frames, `StRel` relating the world to H's state: N's steps (the `ReturnWord`
    call, the store-backs, the unwind) exit with the stop U's halt matches. -/
theorem stopOk_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {bs : BlockSh} {env : HEnv} {hs : Fe.Sonatina.H.State}
    {o : Fe.Sonatina.H.Outcome} {rest : List Frame} {w : World} (hh : stopOk P r bs = true)
    (ht : stepTerm I env hs bs.bU.term = .halt o) (hinv : Inv G s base P b r fr env bs.exit)
    (hbl : b.blocks[fr.block]? = some bs.blkN) (hseg : bs.segs.map (·.1) = carried bs.blkN bs.bU.term)
    (hst : fr.stmt = bs.segs.length) (hq : Quiet rest) (hrel : StRel G s w hs) :
    ∃ e, (∃ m s' w', Steps P host I ⟨fr :: rest⟩ s w m s' w' ∧ StepExits P host I m s' w' e) ∧ OutMatches o e := by
  have hlen : fr.stmt = (carried bs.blkN bs.bU.term).length := by
    rw [hst, ← List.length_map (f := (·.1)), hseg]
  have hblock : fr.body.blocks[fr.block]? = some bs.blkN := hinv.body ▸ hbl
  have hflags : NoFlags fr.body := hinv.body ▸ hinv.flags
  unfold stopOk at hh
  split at hh
  · next op g args hN hU hL =>
    simp only [Bool.and_eq_true] at hh
    obtain ⟨hbi, hc⟩ := hh
    obtain ⟨id, v, sp, hb⟩ := lastCall?_spec hL
    obtain ⟨f, ps, result, tyArgs, hf, hk, hps⟩ := builtinIs_spec hbi
    split at hps
    · next pty hpl =>
      have hps' : ps = #[pty] := Array.toList_inj.mp (by simpa using hpl)
      subst hps'
      obtain ⟨wt, hwt⟩ := Option.isSome_iff_exists.mp hps
      split at hc
      · next x hal =>
        have has : args = #[x] := Array.toList_inj.mp (by simpa using hal)
        subst has
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hcls, hval⟩ := hc
        split at hcls
        · next sg hcl =>
          obtain ⟨y, hy, hr⟩ := hinv.vals _ _ hcl
          rw [valIs_eq hval, Option.bind_some] at hr
          obtain ⟨n, rfl, hev⟩ := valRel_word256 hr
          have hat : AtStmt fr bs.blkN ⟨id, .define v (.call sp g #[x] #[])⟩ := by
            refine ⟨hflags, hblock, ?_, hinv.work⟩
            rw [hlen]
            unfold carried
            rw [hN, hU]
            simpa [Array.back?_eq_getElem?] using hb
          obtain ⟨m, hsteps, hx⟩ := steps_unwind P host I (data := natBytes (n % (wordMod : Int)).toNat 32) (s := s)
            (w := w) (fr := fr) hq (by rw [hblock]; rfl)
          rw [hU] at ht
          simp only [stepTerm, hev, Fe.Sonatina.H.Val.isScalar, ↓reduceIte, TRes.halt.injEq] at ht
          have hd : natBytes (n % (wordMod : Int)).toNat 32 =
              Fe.Sonatina.H.wordBytes (hs.word (.int 256 ((Sem.IntTy.mk 256 sg).pattern n))) :=
            Fe.EVM.natBytes_eq _ (Sem.IntTy.pattern_lt ⟨256, sg⟩ n)
          have hex : ExitRel (.stop (Fe.Sonatina.H.wordBytes (hs.word (.int 256 ((Sem.IntTy.mk 256 sg).pattern n))))
              hs.world) (.stop (natBytes (n % (wordMod : Int)).toNat 32) w) := by
            rw [hd]
            exact .stop hrel.1
          exact ⟨_, ⟨m, s, w, .step (stepTo_returnWord P host I hat hf hk hwt hy hinv.noCopies hq)
            (.step (stepTo_storeBacksNil P host I
              (fr := { fr with work := [.storeBacks [], .unwind (.inr (natBytes (n % (wordMod : Int)).toNat 32)) none] })
              (items := [.unwind (.inr (natBytes (n % (wordMod : Int)).toNat 32)) none]) hblock) hsteps), hx⟩, _, ht.symm,
            hex⟩
        · cases hcls
      · cases hc
    · cases hps
  · cases hh

private theorem getElem?_of_mem_zipIdx {α : Type} :
    ∀ {l : List α} {k : Nat} {x : α} {idx : Nat},
    (x, idx) ∈ l.zipIdx k → k ≤ idx ∧ l[idx - k]? = some x
  | [], _, _, _, h => by simp at h
  | a :: l, k, x, idx, h => by
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with heq | h
    · cases heq; simp
    · obtain ⟨hk, hl⟩ := getElem?_of_mem_zipIdx h
      refine ⟨by omega, ?_⟩
      have hd : idx - k = (idx - (k + 1)) + 1 := by omega
      rw [hd]
      exact hl

private theorem edge_jump_data {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {blks : List BlockSh} {bs : BlockSh} {t : Successor} {d : Nat}
    (hinv : Inv G s base P b r fr env bs.exit) (hed : edgeOk r blks bs t d = true)
    (hblks : ∀ bt ∈ blks, b.blocks[bt.n]? = some bt.blkN ∧
      blockPhisOk b r bt.n bt.u bt.blkN bt.bU bt.base = true) :
    ∃ bt ∈ blks, ∃ vs, bt.n = t.block ∧ bt.u = d ∧ bt.blkN.params.size = t.args.size ∧
      vs.length = t.args.size ∧
      (∀ (j : Nat) (o : Operand) (v : Value), t.args[j]? = some o → vs[j]? = some v →
        fr.env[o.value]? = some (some v)) ∧
      (∀ v ∈ bt.blkN.params, v < fr.env.size) ∧
      (∀ structs env₁, Fe.Sonatina.H.enter structs env (some bs.u) bt.bU = some env₁ →
        Inv G s base P b r (fr.jumpArgs bt.n bt.blkN.params.toList vs) env₁ (headAbs bt)) := by
  obtain ⟨bt, hbt, hn, hu, hsz, hle, hcls, hphis⟩ := edgeOk_spec hed
  obtain ⟨hblkN, hpbok⟩ := hblks bt hbt
  -- Unpack blockPhisOk
  have hpbok' := hpbok
  unfold blockPhisOk at hpbok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Array.all_eq_true,
    List.contains_iff_mem] at hpbok
  obtain ⟨⟨⟨⟨⟨⟨⟨hidU, hndP⟩, hbounds⟩, hndD⟩, _hndS⟩, hvarsIn⟩, hphiOk⟩, hparamOk⟩ := hpbok
  -- Evaluate t.args in fr.env
  have hargDef : ∀ o ∈ t.args, ∃ x, fr.env[o.value]? = some (some x) := by
    intro o ho
    obtain ⟨j, hj, hoj⟩ := Array.mem_iff_getElem.mp ho
    have hlt : j < (bt.blkN.params.toList.zip t.args.toList).length := by
      simp [hsz]; exact hj
    have hmem : (bt.blkN.params[j], o) ∈ bt.blkN.params.toList.zip t.args.toList := by
      refine List.mem_iff_getElem?.mpr ⟨j, ?_⟩
      simp [hj, hoj, show j < bt.blkN.params.size by omega]
    obtain ⟨c, -, hce⟩ := hcls _ _ hmem
    obtain ⟨x, hx, -⟩ := hinv.vals _ _ hce
    exact ⟨x, hx⟩
  obtain ⟨vsArr, hvsArr, hvsSz, hvsGet⟩ := array_mapM_isSome (f := fun o : Operand => Fold.valP fr o.value)
    (xs := t.args) (fun o ho => by
      obtain ⟨x, hx⟩ := hargDef o ho
      simp [Fold.valP, hx])
  refine ⟨bt, hbt, vsArr.toList, hn, hu, hsz, by simpa using hvsSz, ?_, ?_, ?_⟩
  · intro j o v ho hv
    have hget := hvsGet j
    have hv' : vsArr[j]? = some v := by simpa using hv
    rw [ho, hv'] at hget
    simp only [Fold.valP] at hget
    cases hfo : fr.env[o.value]? with
    | none => simp [hfo] at hget
    | some y =>
      cases y with
      | none => simp [hfo] at hget
      | some v' => simp [hfo] at hget; subst hget; rfl
  · intro v hv
    rw [hinv.envSize]
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
    exact hbounds i hi
  · intro structs env₁ he
    obtain ⟨henvAgree, henvGet⟩ := enter_spec he hndD
    -- Facts from Abs.le r (preAbs r bt) bs.exit
    have hle' := hle
    simp only [Abs.le, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem] at hle'
    obtain ⟨⟨⟨hleCls, hleRho⟩, hleVars⟩, hleSlots⟩ := hle'
    have hzipLen : bt.blkN.params.toList.length = vsArr.toList.length := by simp [hsz, hvsSz]
    have hzipNodup : ((bt.blkN.params.toList.zip vsArr.toList).map (·.1)).Nodup := by
      rw [List.map_fst_zip (by omega)]; exact hndP
    have hzipBd : ∀ p ∈ bt.blkN.params.toList.zip vsArr.toList, p.1 < fr.env.size := by
      intro p hp
      rw [hinv.envSize]
      obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp (by simpa using (List.of_mem_zip hp).1)
      rw [← heq]
      exact hbounds i hi
    obtain ⟨hfrBody, hfrPend, hfrBorr, hfrSess, hfrEnvSz, hfrRoots⟩ :=
      foldl_setVal_inv (bt.blkN.params.toList.zip vsArr.toList) fr hinv.body hinv.roots
    refine ⟨rfl, hfrPend ▸ hinv.pending, hfrBorr ▸ hinv.borrows, hfrSess ▸ hinv.sessions, ?_, ?_, ?_, hvarsIn,
      hfrBody, hinv.flags, by simpa [Frame.jumpArgs, hfrEnvSz] using hinv.envSize, hinv.baseLe⟩
    · -- Inv.vals
      intro v c hvc
      by_cases hvMem : v ∈ bt.blkN.params.toList
      · obtain ⟨j, hj, hveq⟩ := List.mem_iff_getElem.mp hvMem
        have hj' : j < bt.blkN.params.size := by simpa using hj
        have hveq' : bt.blkN.params[j] = v := by simpa using hveq
        subst hveq'
        have hjt : j < t.args.size := by simpa [hsz] using hj'
        let arg := t.args[j]
        have hmemZip : (bt.blkN.params[j], arg) ∈ bt.blkN.params.toList.zip t.args.toList := by
          refine List.mem_iff_getElem?.mpr ⟨j, ?_⟩
          simp only [List.getElem?_zip_eq_some, Array.getElem?_toList]
          exact ⟨by simp [hj'], by simp [hjt, arg]⟩
        obtain ⟨c', hvc', hargCls⟩ := hcls _ _ hmemZip
        change bt.base.cls bt.blkN.params[j] = some c at hvc
        rw [hvc] at hvc'; cases hvc'
        obtain ⟨x, hxEnv, hrel⟩ := hinv.vals _ _ hargCls
        have hvVal : vsArr.toList[j]? = some x := by
          have hget := hvsGet j
          have hargEq : t.args[j]? = some arg := by simp [hjt, arg]
          rw [hargEq] at hget
          cases hvj : vsArr[j]? with
          | none => rw [hvj] at hget; simp [Fold.valP, hxEnv] at hget
          | some w =>
            rw [hvj] at hget
            simp [Fold.valP, hxEnv] at hget
            subst hget; simpa using hvj
        have hmemValZip : (bt.blkN.params[j], x) ∈ bt.blkN.params.toList.zip vsArr.toList := by
          refine List.mem_iff_getElem?.mpr ⟨j, ?_⟩
          simp only [List.getElem?_zip_eq_some, Array.getElem?_toList]
          exact ⟨by simp [hj'], by simpa using hvVal⟩
        have hfrEnv : (fr.jumpArgs bt.n bt.blkN.params.toList vsArr.toList).env[bt.blkN.params[j]]? = some (some x) :=
          foldl_setVal_env_get _ _ hzipNodup hmemValZip hzipBd
        refine ⟨x, hfrEnv, ?_⟩
        -- Check whether a phi exists for (bt.n, j)
        have hpok := hparamOk (bt.blkN.params[j], j) (by
          refine List.mem_iff_getElem?.mpr ⟨j, ?_⟩
          simp [hj'])
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hpok
        rcases hpok with ⟨⟨phi, idx⟩, hmemPhi, hlookup⟩ | ⟨hnone, herased⟩
        · rcases hphis phi idx hmemPhi with
            ⟨param', oInc, arg', hlk', hinc, harg', hrArg⟩ |
            ⟨root, -, -, -, hlk', -⟩
          · rw [hlookup] at hlk'; cases hlk'
            have hargEq : arg' = arg := by
              have : t.args[j]? = some arg := by simp [hjt, arg]
              rw [this] at harg'; cases harg'; rfl
            subst hargEq
            have hpokPhi := hphiOk _ hmemPhi
            have hparamEq : bt.blkN.params[j]? = some bt.blkN.params[j] := by simp [hj']
            simp only [hlookup, hparamEq, Bool.and_eq_true, beq_iff_eq] at hpokPhi
            have hvalV := hpokPhi.2.1.1
            have hrv := valIs_eq hvalV
            obtain ⟨_, hphiAt⟩ := getElem?_of_mem_zipIdx hmemPhi
            obtain ⟨o', hv', hinc', hev', henv1⟩ := henvGet idx phi hphiAt
            rw [hinc'] at hinc; cases hinc
            rw [hrv, Option.bind_some, evalOp, henv1]
            rw [hrArg, Option.bind_some, hev'] at hrel
            exact hrel
          · rw [hlookup] at hlk'; cases hlk'
        · have hnone' : r.val bt.blkN.params[j] = none := by
            cases hrv : r.val bt.blkN.params[j] <;> simp [hrv] at hnone ⊢
          rw [hvc] at herased; cases herased
          rw [hnone', Option.bind_none]
          cases x with
          | ref rf => cases rf <;> trivial
          | _ => trivial
      · -- v ∉ bt.blkN.params
        have hpreCls : (preAbs r bt).cls v = some c := by
          unfold preAbs Abs.cls
          rw [lookup_filter_key (fun u => !bt.blkN.params.toList.contains u) v]
          have hvc' : bt.base.dN.lookup v = some c := hvc
          simp [hvMem, hvc']
        have hbsCls : bs.exit.cls v = some c := (hleCls _ (Abs.mem_of_cls hpreCls)).trans hpreCls
        obtain ⟨x, hxEnv, hrel⟩ := hinv.vals _ _ hbsCls
        have hfrEnv : (fr.jumpArgs bt.n bt.blkN.params.toList vsArr.toList).env[v]? = fr.env[v]? :=
          foldl_setVal_env_ne _ _ (by rw [List.map_fst_zip (by omega)]; exact hvMem)
        refine ⟨x, by rw [hfrEnv]; exact hxEnv, ?_⟩
        have hagree : (r.val v).bind (evalOp env₁) = (r.val v).bind (evalOp env) := by
          apply bind_evalOp_agree (dU := (preAbs r bt).dU)
          · intro k hk
            have := hleRho _ (Abs.mem_of_cls hpreCls)
            simpa [hk] using this
          · intro k hk
            have hk' : k ∈ bt.base.dU ∧ k ∉ phiDsts bt.bU := by
              simpa [preAbs] using hk
            exact henvAgree k hk'.2
        rw [hagree]; exact hrel
    · -- Inv.rho
      intro v c hvc k hvk
      by_cases hvMem : v ∈ bt.blkN.params.toList
      · obtain ⟨j, hj, hveq⟩ := List.mem_iff_getElem.mp hvMem
        have hj' : j < bt.blkN.params.size := by simpa using hj
        have hveq' : bt.blkN.params[j] = v := by simpa using hveq
        subst hveq'
        have hpok := hparamOk (bt.blkN.params[j], j) (by
          refine List.mem_iff_getElem?.mpr ⟨j, ?_⟩
          simp [hj'])
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hpok
        rcases hpok with ⟨⟨phi, idx⟩, hmemPhi, hlookup⟩ | ⟨hnone, _⟩
        · have hpokPhi := hphiOk _ hmemPhi
          have hparamEq : bt.blkN.params[j]? = some bt.blkN.params[j] := by simp [hj']
          simp only [hlookup, hparamEq, Bool.and_eq_true, beq_iff_eq] at hpokPhi
          have hvalV := valIs_eq hpokPhi.2.1.1
          rw [hvalV] at hvk; cases hvk
          exact List.contains_iff_mem.mp hpokPhi.2.2
        · cases hrv : r.val bt.blkN.params[j] <;> simp [hrv] at hnone
          rw [hrv] at hvk; cases hvk
      · have hpreCls : (preAbs r bt).cls v = some c := by
          unfold preAbs Abs.cls
          rw [lookup_filter_key (fun u => !bt.blkN.params.toList.contains u) v]
          have hvc' : bt.base.dN.lookup v = some c := hvc
          simp [hvMem, hvc']
        have hkPre := hleRho _ (Abs.mem_of_cls hpreCls)
        simp only [hvk] at hkPre
        exact (List.mem_filter.mp (List.contains_iff_mem.mp hkPre)).1
    · -- RootsInv
      have hpreAgr : ∀ j ∈ rootVars r (preAbs r bt).slots, env₁[j]? = env[j]? := by
        intro j hj
        have hjMem := hleVars _ hj
        have hjNot : j ∉ phiDsts bt.bU := by
          simpa [preAbs] using (List.mem_filter.mp hjMem).2
        exact henvAgree j hjNot
      have hrJump : RootsInv G s base P b r (fr.jumpArgs bt.n bt.blkN.params.toList vsArr.toList)
          bs.exit.slots env := hfrRoots.jump
      refine ⟨fun k info p hbi hrk => ?_, fun k hkSsa => ?_, hrJump.distinct, hrJump.rootProvs, fun k p ad hrk he1 => ?_⟩
      · obtain ⟨bd, ref, hkind, hfr, hv⟩ := hrJump.params k info p hbi hrk
        rw [← hpreAgr p (param_mem_rootVars hrk)] at hv
        exact ⟨bd, ref, hkind, hfr, hv⟩
      · obtain ⟨id, hfr, hb', hid, hslots⟩ := hrJump.slots k hkSsa
        refine ⟨id, hfr, hb', hid, fun o c hl => ?_⟩
        by_cases hkPhi : k ∈ phiSlotRoots r bt.bU
        · -- k is carried by a slot phi
          unfold phiSlotRoots at hkPhi
          simp only [List.mem_filterMap] at hkPhi
          obtain ⟨⟨phi, idx⟩, hmemPhi, hres⟩ := hkPhi
          cases hlk : r.phis.lookup (bt.bU.id, idx) with
          | none => simp [hlk] at hres
          | some src =>
            cases src with
            | slot root =>
              simp only [hlk] at hres
              cases hres
              rw [hidU] at hlk
              have hpokPhi := hphiOk _ hmemPhi
              simp only [hlk, Bool.and_eq_true] at hpokPhi
              obtain ⟨⟨_, hdstMem⟩, hslotBt⟩ := hpokPhi
              cases hlu : bt.base.slots.slots.lookup k with
              | none => simp [hlu] at hslotBt
              | some e =>
                rcases e with ⟨op', c'⟩
                cases op' with
                | imm => simp [hlu] at hslotBt
                | var d' =>
                  simp only [hlu, Bool.and_eq_true, beq_iff_eq] at hslotBt
                  obtain ⟨rfl, hcf⟩ := hslotBt
                  change bt.base.slots.slots.lookup k = some (o, c) at hl
                  rw [hl] at hlu; cases hlu
                  cases hphis phi idx hmemPhi with
                  | inl hbp =>
                    obtain ⟨_, _, _, hlk', -⟩ := hbp
                    rw [hlk] at hlk'; cases hlk'
                  | inr hsp =>
                    obtain ⟨root', oInc, oBt, c'', hlk', hinc, hbtL, hbsL⟩ := hsp
                    rw [hlk] at hlk'; cases hlk'
                    rw [hl] at hbtL; cases hbtL
                    obtain ⟨hc'', y, hy, hrel⟩ := hslots oInc c hbsL
                    refine ⟨hc'', y, hy, ?_⟩
                    obtain ⟨_, hphiAt⟩ := getElem?_of_mem_zipIdx hmemPhi
                    obtain ⟨o', hv', hinc', hev', henv1⟩ := henvGet idx phi hphiAt
                    rw [hinc'] at hinc; cases hinc
                    rw [evalOp, henv1, ← hev']; exact hrel
            | _ => simp [hlk] at hres
        · -- k is not in phiSlotRoots: inherited via preAbs and SlotAbs.le
          have hpreL : (preAbs r bt).slots.slots.lookup k = some (o, c) := by
            change bt.base.slots.slots.lookup k = some (o, c) at hl
            unfold preAbs
            rw [lookup_filter_key (fun u => !(phiSlotRoots r bt.bU).contains u) k]
            simp [hkPhi, hl]
          have hbsL := SlotAbs.le_lookup hleSlots hpreL
          obtain ⟨hcf, y, hy, hrel⟩ := hslots o c hbsL
          refine ⟨hcf, y, hy, ?_⟩
          cases o with
          | imm => exact hrel
          | var j =>
            have hjRV : j ∈ rootVars r (preAbs r bt).slots := slot_mem_rootVars hpreL
            simpa [evalOp, hpreAgr j hjRV] using hrel
      · exact hrJump.paramsLt k p ad hrk (by rwa [← hpreAgr p (param_mem_rootVars hrk)])

/-- The edge a block's U terminator takes, when it goes to a block: N takes the edge to the block of `blks` it is
    carried by, in one step, binding `bt.blkN.params` to `t.args`, and `Inv` holds there after `H.enter`. -/
theorem term_goto {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {U : HModule} {blks : List BlockSh} {bs : BlockSh}
    {hs : Fe.Sonatina.H.State} {dest : Nat} {rest : List Frame} {w : World}
    (htok : blkTermOk P U r blks bs = true)
    (hblks : ∀ bt ∈ blks, b.blocks[bt.n]? = some bt.blkN ∧
      blockPhisOk b r bt.n bt.u bt.blkN bt.bU bt.base = true)
    (hat : AtTerm fr bs.blkN) (hinv : Inv G s base P b r fr env bs.exit)
    (ht : stepTerm I env hs bs.bU.term = .goto dest) :
    ∃ bt ∈ blks, ∃ fr', dest = bt.u ∧ fr'.block = bt.n ∧ fr'.stmt = 0 ∧
      StepTo P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧
      ∀ structs env₁, Fe.Sonatina.H.enter structs env (some bs.u) bt.bU = some env₁ →
        Inv G s base P b r fr' env₁ (headAbs bt) := by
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
    obtain ⟨bt, hbt, vs, hn, hu, hsz, hvs, ha, hpb, hinvT⟩ := edge_jump_data hinv htok hblks
    obtain ⟨hbl, -⟩ := hblks bt hbt
    refine ⟨bt, hbt, fr.jumpArgs bt.n bt.blkN.params.toList vs, hu.symm, rfl, rfl, ?_, hinvT⟩
    rw [hn]
    exact stepTo_goto P host I hat hN (by rw [hfb, ← hn]; exact hbl) hsz hpb hvs ha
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
        obtain ⟨bt, hbt, vs, hn, hu, hsz, hvs, ha, hpb, hinvT⟩ := edge_jump_data hinv hedge hblks
        obtain ⟨hbl, -⟩ := hblks bt hbt
        refine ⟨bt, hbt, fr.jumpArgs bt.n bt.blkN.params.toList vs, hd.trans hu.symm, rfl, rfl, ?_, hinvT⟩
        rw [hn]
        exact stepTo_branch P host I hat hN hx (by rw [hfb, ← hn]; exact hbl) hsz hpb hvs ha
    · cases hcls
  · next hU =>
    rw [hU] at ht
    simp only [stepTerm] at ht
    cases ht
  · obtain ⟨h1, h2, h3⟩ := stepTerm_goto ht
    rcases Bool.or_eq_true_iff.mp htok with hh | hh
    · rcases haltOk_term hh with ⟨a, b', hU⟩ | ⟨a, l, hU⟩
      · exact absurd hU (h1 a b')
      · exact absurd hU (h2 a l)
    · obtain ⟨o, hU⟩ := stopOk_term hh
      exact absurd hU (h3 o)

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
  have hs : stopOk P r bs = false := by
    cases hs : stopOk P r bs
    · rfl
    · obtain ⟨o, h⟩ := stopOk_term hs
      rw [hU] at h
      cases h
  unfold blkTermOk at htok
  rw [hU] at htok ⊢
  split at htok
  · exact htok
  all_goals first | cases htok | simp_all

/-- A block whose U terminator halts after its instructions went on: one `haltOk` or `stopOk` accepts (a block U ends
    by calling a function with no `ret` never goes on), its frame past the statements U's instructions carry, over
    quiet caller frames.  N's steps exit with an exit the halt matches. -/
theorem term_halt {P : Program} {host : Fe.Host.Host Env World} {S : HSection} {I : ExecutionEnv} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {blks : List BlockSh} {bs : BlockSh}
    {env env₂ : HEnv} {hs hs₂ : Fe.Sonatina.H.State} {o : Fe.Sonatina.H.Outcome} {rest : List Frame} {w : World}
    (htok : blkTermOk P S.module r blks bs = true) (hbody : ExecBody S I env bs.bU.body hs (.cont env₂ hs₂))
    (ht : stepTerm I env₂ hs₂ bs.bU.term = .halt o) (hinv : Inv G s base P b r fr env₂ bs.exit)
    (hbl : b.blocks[fr.block]? = some bs.blkN) (hseg : bs.segs.map (·.1) = carried bs.blkN bs.bU.term)
    (hst : fr.stmt = bs.segs.length) (hq : Quiet rest) (hrel : StRel G s w hs₂) :
    ∃ e, (∃ m s' w', Steps P host I ⟨fr :: rest⟩ s w m s' w' ∧ StepExits P host I m s' w' e) ∧ OutMatches o e := by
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
  · rcases Bool.or_eq_true_iff.mp htok with hh | hh
    · obtain ⟨e, hx, hm⟩ := haltOk_sound (rest := rest) (w := w) hh ht hinv hbl hseg hst
      exact ⟨e, ⟨_, s, w, .refl _ _ _, hx⟩, hm⟩
    · exact stopOk_sound hh ht hinv hbl hseg hst hq hrel

end Fe.Link2
