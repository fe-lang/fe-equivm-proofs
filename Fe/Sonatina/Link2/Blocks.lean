import Fe.Sonatina.Link2.Call
import Fe.Sonatina.Link2.Ops
import Fe.Sonatina.Link2.Slots

/-!
# The blocks of a body (`s4/link2/POC-PLAN.md` §3.4, C11; tip T4c7: C11a)

The checker (`shapeOf`, `Link2/FuncCheck.lean`) reads a body as the graph of the N blocks it reaches from the entry, each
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

The bases are not trusted: `FuncCheck.lean`'s finder takes, in reverse postorder, the meet of the exits of the edges into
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
    (rootVars r a.slots).all a.dU.contains && SlotAbs.le a.slots a'.slots &&
    a.written.all (fun w => a.dU.contains w.1 && a'.written.contains w) &&
    decide (a'.spent ≤ a.spent) &&
    a.slots.extSnaps.all (fun v => (a.cls v).isSome && a'.slots.extSnaps.contains v &&
      (!(a.dN.countP (·.1 == v) == 1) || a'.dN.countP (·.1 == v) == 1)) &&
    a.tags.all (fun t => a.dU.contains t.1 && a'.tags.contains t)

/-- `Inv` under a state gives `Inv` under a weaker one. -/
theorem Inv.weaken {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a a' : Abs} (h : Inv G s base P b r fr env a') (hle : Abs.le r a a' = true) :
    Inv G s base P b r fr env a := by
  simp only [Abs.le, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq,
    List.contains_iff_mem, decide_eq_true_eq] at hle
  obtain ⟨⟨⟨⟨⟨⟨⟨hcls, hrho⟩, hvars⟩, hsl⟩, hwr⟩, hsp⟩, hext⟩, htags⟩ := hle
  refine ⟨h.work, h.pending, h.borrows, h.sessions, fun v c hc => ?_, fun v c hc k hk => ?_, h.roots.weaken hsl,
    hvars, h.body, h.flags, h.envSize, h.baseLe, fun k off len hw => ?_, Nat.le_trans h.spent hsp, ?_, ?_, fun u k ht => ?_⟩
  · exact h.vals v c ((hcls _ (Abs.mem_of_cls hc)).trans hc)
  · have := hrho _ (Abs.mem_of_cls hc)
    simpa [hk] using this
  · obtain ⟨hk, hm⟩ := hwr _ hw
    exact ⟨hk, (h.written k off len hm).2⟩
  · intro v hv
    exact (hext v hv).1.1
  · intro v hv hcnt c hc
    obtain ⟨⟨_, hv'⟩, hcntOr⟩ := hext v hv
    have hcnt' : a'.dN.countP (·.1 == v) = 1 := by
      rcases hcntOr with hne | heq
      · simp [hcnt] at hne
      · exact heq
    exact h.extSnaps v hv' hcnt' c ((hcls _ (Abs.mem_of_cls hc)).trans hc)
  · obtain ⟨hu, hm⟩ := htags _ ht
    exact ⟨hu, (h.tags u k hm).2⟩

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
    h.baseLe, h.written, h.spent, h.extIn, h.extSnaps, h.tags⟩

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

private theorem foldl_setVal_roots_ssa {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec}
    {env : HEnv} {slots : SlotAbs} {k : RootId} (hk : ssaSlot b r k = true) :
    ∀ (l : List (ValueId × Value)) (fr : Frame),
      fr.body = b → RootsInv G s base P b r fr slots env →
      (l.foldl (fun fr (p, v) => fr.setVal p v) fr).roots[k]? = fr.roots[k]?
  | [], _, _, _ => rfl
  | (p, v) :: l, fr, hb, hr => by
    simp only [List.foldl_cons]
    have h1 := foldl_setVal_roots_ssa hk l (fr.setVal p v) hb (hr.setVal hb)
    obtain ⟨id, hfr, -⟩ := hr.slots k hk
    rw [h1, (hr.roots_setVal (v := p) (y := v) hb).2 k hk _ hfr, hfr]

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

/-- `matchEnum` on an enum value `.variant tag xs` steps to the matched target (case or default). -/
theorem stepTo_matchEnum {fr : Frame} {blk blkT : Block} {op : Operand} {enumTy : TypeId}
    {cases : Array MatchCase} {def_ : Option Successor} {tag : Nat} {xs : Array Value}
    {vinfo : ValueInfo} {tinfo : TypeInfo} {target : Successor} {vs : List Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (h : AtTerm fr blk) (ht : blk.terminator = .matchEnum op enumTy cases def_)
    (hv : fr.env[op.value]? = some (some (.variant tag xs)))
    (hvi : fr.body.values[op.value]? = some vinfo) (hti : P.types[vinfo.ty]? = some tinfo)
    (htgt : ((cases.find? (·.variant == tag)).map (·.target) <|> def_) = some target)
    (hT : fr.body.blocks[target.block]? = some blkT)
    (hsz : blkT.params.size = target.args.size)
    (hpb : ∀ v ∈ blkT.params, v < fr.env.size) (hvs : vs.length = target.args.size)
    (ha : ∀ (j : Nat) (o : Operand) (v : Value), target.args[j]? = some o → vs[j]? = some v →
      fr.env[o.value]? = some (some v)) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.jumpArgs target.block blkT.params.toList vs :: rest⟩ s w := by
  have hetag : (enumTag P host fr op : InterpM Env World Nat) = pure tag := by
    unfold enumTag
    simp only [Frame.value, Frame.valueTy, hv, hvi, typeInfo, expectSome_some, map_pure, pure_bind, hti]
    cases tinfo.kind <;> rfl
  unfold StepTo
  rw [step_atTerm P host h, ht]
  simp only [execTerminator, hetag, pure_bind, htgt, jump_eq h.flags hT hsz hpb hvs ha]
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

theorem intrinsic_panic {bname : Builtin} {result : TypeId} {tyArgs : Array TypeId}
    (hb : bname = .Panic ∨ bname = .Todo)
    (hs : (scalarArgs P host false #[] #[] : InterpM Env World (Array TypeId × Array Value)) = pure (#[], #[])) :
    (intrinsic P host (.builtin bname) #[] result tyArgs #[] : InterpM Env World Value) =
      liftHost (Fe.M.fail .trap) := by
  have hne : ((#[] : Array TypeId).size != (#[] : Array Value).size) = false := rfl
  have h0 : ((#[] : Array TypeId)[0]? <|> some result) = some result := rfl
  rcases hb with rfl | rfl <;> (unfold intrinsic; simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_bind, hs, h0, expectSome_some])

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

/-- `define v = call g()` of the builtin `Panic` or `Todo`: traps (`.trap`). -/
theorem stepExits_panic {bname : Builtin} {fr : Frame} {blk : Block} {id v : Nat} {sp : String} {g : FuncId} {f : Func}
    {result : TypeId} {tyArgs : Array TypeId} {rest : List Frame} {s : InterpState} {w : World}
    (hb : bname = .Panic ∨ bname = .Todo)
    (h : AtStmt fr blk ⟨id, .define v (.call sp g #[] #[])⟩) (hg : P.funcs[g]? = some f)
    (hk : f.kind = .intrinsic (.builtin bname) #[] result tyArgs) :
    StepExits P host I ⟨fr :: rest⟩ s w .trap := by
  have hsp : Fold.scalarArgsP P #[] #[] = some (#[], #[]) := by
    simp only [Fold.scalarArgsP, List.zip_toArray, List.zip_nil_left, List.mapM_toArray, List.mapM_nil, map_pure,
      pure_bind, List.map_toArray, List.map_nil]
    rfl
  have hs := Fold.scalarArgsP_eq (ρ := Env) (σ := World) host false hsp
  unfold StepExits
  rw [step_atStmt P host h]
  rcases hb with rfl | rfl
  · simp only [execStatement, statementWork, hg, expectSome_some, pure_bind, hk, Array.mapM_empty, hs,
      intrinsic_panic P host (.inl rfl) hs]
    simp only [go_map, go_bind, go_liftHost, Fe.M.exec_bind, Fe.M.exec_fail]
  · simp only [execStatement, statementWork, hg, expectSome_some, pure_bind, hk, Array.mapM_empty, hs,
      intrinsic_panic P host (.inr rfl) hs]
    simp only [go_map, go_bind, go_liftHost, Fe.M.exec_bind, Fe.M.exec_fail]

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

/-- Like `stepTo_returnWord`, for `QuietB` caller frames (allowing non-unwinding work items such as `.located`). -/
theorem stepTo_returnWordB {fr : Frame} {blk : Block} {id v : Nat} {sp : String} {g : FuncId} {f : Func}
    {pty t result : TypeId} {tyArgs : Array TypeId} {x : Operand} {n : Int} {rest : List Frame} {s : InterpState}
    {w : World} (h : AtStmt fr blk ⟨id, .define v (.call sp g #[x] #[])⟩) (hg : P.funcs[g]? = some f)
    (hk : f.kind = .intrinsic (.builtin .ReturnWord) #[pty] result tyArgs) (ht : wordTy? P pty = some t)
    (hx : fr.env[x.value]? = some (some (.int n))) (hc : frameCopies fr = #[]) (hq : QuietB rest) :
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
    · rw [h.work] at hw; simp at hw
    · obtain ⟨it, hit, hunw⟩ := List.any_eq_true.mp hw
      have hall := List.all_eq_true.mp (hq c hc').1 it hit
      cases it <;> simp at hunw hall
  · rfl

/-- Like `steps_unwind`, for `QuietB` caller frames. -/
theorem steps_unwindB {data : ByteArray} {s : InterpState} {w : World} :
    ∀ {rest : List Frame} {fr : Frame}, QuietB rest → (fr.body.blocks[fr.block]?).isSome = true →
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
    obtain ⟨m, hst, hx⟩ := steps_unwindB (rest := rest) (fr := { c with pending := none })
      (fun c' hc' => hq c' (List.mem_cons_of_mem _ hc')) hcb
    refine ⟨m, .step ?_ (.step (stepTo_storeBacksNil P host I
      (fr := { c with work := [.storeBacks [], .unwind (.inr data) none], pending := none })
      (items := [.unwind (.inr data) none]) hcblk) hst), hx⟩
    unfold StepTo
    simp only [Sem.step, hblk, expectSome_some, pure_bind, stepWork, heldCopies_empty c hcc]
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
  | .unreachable, .revertWord .. | .unreachable, .base (.evmRevert ..)
  | .unreachable, .base .evmInvalid | .unreachable, .returnWord _ =>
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
    (h2 : ∀ a l, t ≠ .base (.evmRevert a l)) (h3 : t ≠ .base .evmInvalid) (h4 : ∀ o, t ≠ .returnWord o) :
    carried blkN t = blkN.statements.toList := by
  unfold carried
  split
  · next _ a b _ => exact absurd rfl (h1 a b)
  · next _ a l _ => exact absurd rfl (h2 a l)
  · next _ _ => exact absurd rfl h3
  · next _ o _ => exact absurd rfl (h4 o)
  · rfl

/-- A U terminator that goes to a block is no halt's. -/
theorem stepTerm_goto {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State} {t : HTerm} {d : Nat}
    (h : stepTerm I env st t = .goto d) :
    (∀ a b, t ≠ .revertWord a b) ∧ (∀ a l, t ≠ .base (.evmRevert a l)) ∧
      t ≠ .base .evmInvalid ∧ ∀ o, t ≠ .returnWord o := by
  refine ⟨fun a b he => ?_, fun a l he => ?_, fun he => ?_, fun o he => ?_⟩ <;> subst he <;> simp only [stepTerm] at h <;>
    repeat' (split at h)
  all_goals cases h

/-- The blocks an N terminator leads to, against the U terminator: a `branch` on a U immediate, the side U takes. -/
def termSuccs : Terminator → HTerm → List BlockId
  | .goto t, _ => [t.block]
  | .branch _ t e, .base (.br (.imm _ x) _ _) => [if x != 0 then t.block else e.block]
  | .branch _ t e, _ => [t.block, e.block]
  | .matchEnum _ _ cases def_, .base (.brTable _ _ _) =>
    cases.toList.map (·.target.block) ++ (def_.map (·.block)).toList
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
  { dN := bs.base.dN.filter fun p => !ps.contains p.1
    dU := bs.base.dU.filter fun k => !dsts.contains k
    slots := {
      slots := bs.base.slots.slots.filter fun e => !sroots.contains e.1
      extSnaps := bs.base.slots.extSnaps.filter fun v => !ps.contains v }
    written := bs.base.written
    spent := bs.base.spent
    tags := bs.base.tags }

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
      ((r.val v).isNone && base.cls v == some .erased)) &&
  base.slots.extSnaps.all (fun v => !blkN.params.any (· == v))

/-- The edge from the block `bs` along `t` to the U block `d`: a block `bt` of `blks` reads `t`'s target, carried by
    `d`, `preAbs r bt` is weaker than `bs.exit`, `t.args` matches `bt.blkN.params` in count and classes, and every U
    phi of `bt.bU` has an incoming operand for `bs.u` matching the edge's argument (`blockParam`) or source slot state
    (`slot`). -/
def edgeOkFrom (r : FnRec) (srcU : Nat) (srcExit : Abs) (blks : List BlockSh) (t : Successor) (d : Nat) : Bool :=
  match blks.find? (·.n == t.block) with
  | some bt =>
    bt.u == d &&
    bt.blkN.params.size == t.args.size &&
    Abs.le r (preAbs r bt) srcExit &&
    (bt.blkN.params.toList.zip t.args.toList).all (fun (v, arg) =>
      match bt.base.cls v with
      | some c => srcExit.cls arg.value == some c
      | none => false) &&
    (bt.bU.phis.zipIdx).all (fun (phi, idx) =>
      match phi.incoming.find? (·.2 == srcU), r.phis.lookup (bt.u, idx) with
      | some (oInc, _), some (.blockParam blk param) =>
        blk == bt.n &&
        match t.args[param]? with
        | some arg => valIs r arg.value (some oInc)
        | none => false
      | some (oInc, _), some (.slot root) =>
        match bt.base.slots.slots.lookup root, srcExit.slots.slots.lookup root with
        | some (_, c), some (oSrc, cSrc) => opEq oSrc oInc && decide (cSrc = c)
        | _, _ => false
      | _, _ => false)
  | none => false

def edgeOk (r : FnRec) (blks : List BlockSh) (bs : BlockSh) (t : Successor) (d : Nat) : Bool :=
  edgeOkFrom r bs.u bs.exit blks t d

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
  | .unreachable, .base .evmInvalid, some (g, args) =>
    args.isEmpty && (builtinIs P g .Panic (·.isEmpty) || builtinIs P g .Todo (·.isEmpty))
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

theorem edgeOk_spec_from {r : FnRec} {srcU : Nat} {srcExit : Abs} {blks : List BlockSh}
    {t : Successor} {d : Nat} (h : edgeOkFrom r srcU srcExit blks t d = true) :
    ∃ bt ∈ blks, bt.n = t.block ∧ bt.u = d ∧ bt.blkN.params.size = t.args.size ∧
      Abs.le r (preAbs r bt) srcExit = true ∧
      (∀ v arg, (v, arg) ∈ bt.blkN.params.toList.zip t.args.toList →
        ∃ c, bt.base.cls v = some c ∧ srcExit.cls arg.value = some c) ∧
      (∀ phi idx, (phi, idx) ∈ bt.bU.phis.zipIdx →
        (∃ param oInc arg, r.phis.lookup (bt.u, idx) = some (.blockParam bt.n param) ∧
          phi.incoming.find? (·.2 == srcU) = some (oInc, srcU) ∧
          t.args[param]? = some arg ∧ r.val arg.value = some oInc) ∨
        (∃ root oInc oBt c, r.phis.lookup (bt.u, idx) = some (.slot root) ∧
          phi.incoming.find? (·.2 == srcU) = some (oInc, srcU) ∧
          bt.base.slots.slots.lookup root = some (oBt, c) ∧
          srcExit.slots.slots.lookup root = some (oInc, c))) := by
  unfold edgeOkFrom at h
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
      cases hinc : phi.incoming.find? (·.2 == srcU) with
      | none => simp [hinc] at hp
      | some inc =>
        have heq : inc.2 = srcU := by simpa using List.find?_some hinc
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
              cases hbs : srcExit.slots.slots.lookup root with
              | none => simp [hbt, hbs] at hp
              | some ebs =>
                rcases ebs with ⟨oSrc, cSrc⟩
                simp only [hbt, hbs, Bool.and_eq_true, decide_eq_true_eq] at hp
                obtain ⟨ho, hcEq⟩ := hp
                rw [opEq_eq ho, hcEq] at hbs
                exact .inr ⟨root, inc.1, oBt, c, rfl, by rw [← heq], hbt, hbs⟩
  · cases h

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
          bs.exit.slots.slots.lookup root = some (oInc, c))) :=
  edgeOk_spec_from h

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
    (∃ a b, bs.bU.term = .revertWord a b) ∨ (∃ a l, bs.bU.term = .base (.evmRevert a l)) ∨
      bs.bU.term = .base .evmInvalid := by
  unfold haltOk at h
  split at h
  · exact .inl ⟨_, _, by assumption⟩
  · exact .inr (.inl ⟨_, _, by assumption⟩)
  · exact .inr (.inr (by assumption))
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
  · next g args hN hU hL =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Array.isEmpty_iff] at hh
    obtain ⟨rfl, hbi⟩ := hh
    obtain ⟨id, v, sp, hb⟩ := lastCall?_spec hL
    have hat : AtStmt fr bs.blkN ⟨id, .define v (.call sp g #[] #[])⟩ := by
      refine ⟨hflags, hblock, ?_, hinv.work⟩
      rw [hlen]
      unfold carried
      rw [hN, hU]
      simpa [Array.back?_eq_getElem?] using hb
    rw [hU] at ht
    simp only [stepTerm, TRes.halt.injEq] at ht
    rcases hbi with hbi | hbi
    · obtain ⟨f, ps, result, tyArgs, hf, hk, hps⟩ := builtinIs_spec hbi
      simp only [Array.isEmpty_iff] at hps; subst hps
      exact ⟨_, stepExits_panic P host I (.inl rfl) hat hf hk, _, ht.symm, .trap⟩
    · obtain ⟨f, ps, result, tyArgs, hf, hk, hps⟩ := builtinIs_spec hbi
      simp only [Array.isEmpty_iff] at hps; subst hps
      exact ⟨_, stepExits_panic P host I (.inr rfl) hat hf hk, _, ht.symm, .trap⟩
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

/-- Like `stopOk_sound`, for `QuietB` caller frames. -/
theorem stopOk_soundB {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {bs : BlockSh} {env : HEnv} {hs : Fe.Sonatina.H.State}
    {o : Fe.Sonatina.H.Outcome} {rest : List Frame} {w : World} (hh : stopOk P r bs = true)
    (ht : stepTerm I env hs bs.bU.term = .halt o) (hinv : Inv G s base P b r fr env bs.exit)
    (hbl : b.blocks[fr.block]? = some bs.blkN) (hseg : bs.segs.map (·.1) = carried bs.blkN bs.bU.term)
    (hst : fr.stmt = bs.segs.length) (hq : QuietB rest) (hrel : StRel G s w hs) :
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
          obtain ⟨m, hsteps, hx⟩ := steps_unwindB P host I (data := natBytes (n % (wordMod : Int)).toNat 32) (s := s)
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
          exact ⟨_, ⟨m, s, w, .step (stepTo_returnWordB P host I hat hf hk hwt hy hinv.noCopies hq)
            (.step (stepTo_storeBacksNil P host I
              (fr := { fr with work := [.storeBacks [], .unwind (.inr (natBytes (n % (wordMod : Int)).toNat 32)) none] })
              (items := [.unwind (.inr (natBytes (n % (wordMod : Int)).toNat 32)) none]) hblock) hsteps), hx⟩, _, ht.symm,
            hex⟩
        · cases hcls
      · cases hc
    · cases hps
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

theorem edge_jump_data_from {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {srcU : Nat} {srcExit : Abs} {blks : List BlockSh} {t : Successor} {d : Nat}
    (hinv : Inv G s base P b r fr env srcExit) (hed : edgeOkFrom r srcU srcExit blks t d = true)
    (hblks : ∀ bt ∈ blks, b.blocks[bt.n]? = some bt.blkN ∧
      blockPhisOk b r bt.n bt.u bt.blkN bt.bU bt.base = true) :
    ∃ bt ∈ blks, ∃ vs, bt.n = t.block ∧ bt.u = d ∧ bt.blkN.params.size = t.args.size ∧
      vs.length = t.args.size ∧
      (∀ (j : Nat) (o : Operand) (v : Value), t.args[j]? = some o → vs[j]? = some v →
        fr.env[o.value]? = some (some v)) ∧
      (∀ v ∈ bt.blkN.params, v < fr.env.size) ∧
      (∀ structs env₁, Fe.Sonatina.H.enter structs env (some srcU) bt.bU = some env₁ →
        Inv G s base P b r (fr.jumpArgs bt.n bt.blkN.params.toList vs) env₁ (headAbs bt)) := by
  obtain ⟨bt, hbt, hn, hu, hsz, hle, hcls, hphis⟩ := edgeOk_spec_from hed
  obtain ⟨hblkN, hpbok⟩ := hblks bt hbt
  -- Unpack blockPhisOk
  have hpbok' := hpbok
  unfold blockPhisOk at hpbok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Array.all_eq_true,
    List.contains_iff_mem] at hpbok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hidU, hndP⟩, hbounds⟩, hndD⟩, _hndS⟩, hvarsIn⟩, hphiOk⟩, hparamOk⟩, hExtNotP⟩ := hpbok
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
    -- Facts from Abs.le r (preAbs r bt) srcExit
    have hle' := hle
    simp only [Abs.le, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq,
      List.contains_iff_mem, decide_eq_true_eq] at hle'
    obtain ⟨⟨⟨⟨⟨⟨⟨hleCls, hleRho⟩, hleVars⟩, hleSlots⟩, hleWr⟩, hleSp⟩, hleExt⟩, hleTags⟩ := hle'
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
      hfrBody, hinv.flags, by simpa [Frame.jumpArgs, hfrEnvSz] using hinv.envSize, hinv.baseLe, ?_,
      Nat.le_trans hinv.spent hleSp, ?_, ?_, ?_⟩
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
        have hbsCls : srcExit.cls v = some c := (hleCls _ (Abs.mem_of_cls hpreCls)).trans hpreCls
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
          srcExit.slots env := hfrRoots.jump
      refine ⟨fun k info p hbi hrk => ?_, fun k hkSsa => ?_, hrJump.distinct, hrJump.rootProvs,
        fun k p ad hrk he1 => ?_, fun k z u c hrk hl => ?_⟩
      · obtain ⟨bd, ref, hkind, hfr, hv⟩ := hrJump.params k info p hbi hrk
        rw [← hpreAgr p (param_mem_rootVars hrk)] at hv
        exact ⟨bd, ref, hkind, hfr, hv⟩
      · obtain ⟨id, hfr, hb', hid, hno, hslots⟩ := hrJump.slots k hkSsa
        refine ⟨id, hfr, hb', hid, hno, fun o c hl => ?_⟩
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
      · have hkPhi : k ∉ phiSlotRoots r bt.bU := by
          intro hkPhi
          unfold phiSlotRoots at hkPhi
          simp only [List.mem_filterMap] at hkPhi
          obtain ⟨⟨phi, idx⟩, hmemPhi, hres⟩ := hkPhi
          have hpokPhi := hphiOk _ hmemPhi
          rw [hidU] at hres
          cases hlk : r.phis.lookup (bt.u, idx) with
          | none => simp [hlk] at hres
          | some src =>
            cases src with
            | slot root =>
              simp only [hlk, Option.some.injEq] at hres
              subst hres
              simp only [hlk, Bool.and_eq_true] at hpokPhi
              rcases (ssaSlot_kind hpokPhi.1.1).1 with h | ⟨p, h⟩ <;> rw [hrk] at h <;> cases h
            | _ => simp [hlk] at hres
        have hpreL : (preAbs r bt).slots.slots.lookup k = some (.var u, .obj c) := by
          change bt.base.slots.slots.lookup k = some (.var u, .obj c) at hl
          unfold preAbs
          rw [lookup_filter_key (fun u => !(phiSlotRoots r bt.bU).contains u) k]
          simp [hkPhi, hl]
        rw [hpreAgr u (slot_mem_rootVars hpreL)]
        exact hrJump.objSlots k z u c hrk (SlotAbs.le_lookup hleSlots hpreL)
    · -- Inv.written
      intro k off len hw
      obtain ⟨hkPre, hm⟩ := hleWr (k, off, len) hw
      have hkFilt := List.mem_filter.mp hkPre
      have hkNotDst : k ∉ phiDsts bt.bU := by simpa using hkFilt.2
      exact ⟨hkFilt.1, fun blk o he => (hinv.written k off len hm).2 blk o (by rwa [← henvAgree k hkNotDst])⟩
    · -- Inv.extIn
      intro v hv
      have hnotP : v ∉ bt.blkN.params.toList := by
        have hp := hExtNotP v hv
        simp only [Bool.not_eq_true', Array.any_eq_false, beq_iff_eq] at hp
        intro hm
        obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hm)
        exact absurd heq (hp i hi)
      have hvPre : v ∈ (preAbs r bt).slots.extSnaps :=
        List.mem_filter.mpr ⟨hv, by simpa [List.contains_iff_mem] using hnotP⟩
      have hpreSome := (hleExt v hvPre).1.1
      obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hpreSome
      have hbtC0 : bt.base.cls v = some c0 := by
        unfold preAbs Abs.cls at hc0
        rw [lookup_filter_key (fun u => !bt.blkN.params.toList.contains u) v] at hc0
        exact by simpa [Abs.cls, List.contains_iff_mem, hnotP] using hc0
      change (bt.base.cls v).isSome
      simp [hbtC0]
    · -- Inv.extSnaps
      intro v hv hcnt c hvc
      change bt.base.dN.countP (·.1 == v) = 1 at hcnt
      change bt.base.cls v = some (.snap c) at hvc
      have hnotP : v ∉ bt.blkN.params.toList := by
        have hp := hExtNotP v hv
        simp only [Bool.not_eq_true', Array.any_eq_false, beq_iff_eq] at hp
        intro hm
        obtain ⟨i, hi, heq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hm)
        exact absurd heq (hp i hi)
      have hvPre : v ∈ (preAbs r bt).slots.extSnaps :=
        List.mem_filter.mpr ⟨hv, by simpa [List.contains_iff_mem] using hnotP⟩
      have hpreC : (preAbs r bt).cls v = some (.snap c) := by
        unfold preAbs Abs.cls
        rw [lookup_filter_key (fun u => !bt.blkN.params.toList.contains u) v]
        simpa [Abs.cls, List.contains_iff_mem, hnotP] using hvc
      have hpreCnt : (preAbs r bt).dN.countP (·.1 == v) = 1 := by
        unfold preAbs
        have hfk : ∀ (q : ValueId → Bool) (l : List (ValueId × Class)),
            (l.filter fun e => q e.1).countP (·.1 == v) =
              if q v then l.countP (·.1 == v) else 0 := by
          intro q l; induction l with
          | nil => simp
          | cons e l ih =>
            rcases e with ⟨k, ck⟩
            by_cases he : k = v
            · subst he; by_cases hq : q k <;> simp [hq, ih]
            · have hb : (k == v) = false := beq_false_of_ne he
              by_cases hq : q k <;> simp [hq, hb, ih]
        rw [hfk (fun u => !bt.blkN.params.toList.contains u) bt.base.dN]
        simpa [List.contains_iff_mem, hnotP] using hcnt
      obtain ⟨⟨_, hvSrc⟩, hcntOr⟩ := hleExt v hvPre
      have hsrcCnt : srcExit.dN.countP (·.1 == v) = 1 := by
        rcases hcntOr with hne | heq
        · simp [hpreCnt] at hne
        · exact heq
      have hsrcC : srcExit.cls v = some (.snap c) := (hleCls _ (Abs.mem_of_cls hpreC)).trans hpreC
      obtain ⟨cid, path, hfrV, hne⟩ := hinv.extSnaps v hvSrc hsrcCnt c hsrcC
      refine ⟨cid, path, ?_, fun k hk id hid => ?_⟩
      · have hnotMap : v ∉ (bt.blkN.params.toList.zip vsArr.toList).map (·.1) := by
          rw [List.map_fst_zip (by omega)]; exact hnotP
        simpa [Frame.jumpArgs] using (foldl_setVal_env_ne _ fr hnotMap).trans hfrV
      · have hsame := foldl_setVal_roots_ssa hk (bt.blkN.params.toList.zip vsArr.toList) fr hinv.body hinv.roots
        simp only [Frame.jumpArgs] at hid
        rw [hsame] at hid
        exact hne k hk id hid
    · -- Inv.tags
      intro u k ht
      obtain ⟨huPre, hm⟩ := hleTags (u, k) ht
      have huFilt := List.mem_filter.mp huPre
      have huNotDst : u ∉ phiDsts bt.bU := by simpa using huFilt.2
      obtain ⟨_, tb, hs', he⟩ := hinv.tags u k hm
      exact ⟨huFilt.1, tb, hs', by rwa [henvAgree u huNotDst]⟩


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
        Inv G s base P b r (fr.jumpArgs bt.n bt.blkN.params.toList vs) env₁ (headAbs bt)) :=
  edge_jump_data_from hinv hed hblks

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
  · obtain ⟨h1, h2, h3, h4⟩ := stepTerm_goto ht
    rcases Bool.or_eq_true_iff.mp htok with hh | hh
    · rcases haltOk_term hh with ⟨a, b', hU⟩ | ⟨a, l, hU⟩ | hU
      · exact absurd hU (h1 a b')
      · exact absurd hU (h2 a l)
      · exact absurd hU h3
    · obtain ⟨o, hU⟩ := stopOk_term hh
      exact absurd hU (h4 o)

/-- A block whose U terminator returns: a `return` against `ret`, which A6's `termOk` accepts. -/
theorem term_ret {P : Program} {U : HModule} {r : FnRec} {blks : List BlockSh} {bs : BlockSh} {I : ExecutionEnv}
    {env : HEnv} {hs : Fe.Sonatina.H.State} {vals : List Fe.Sonatina.H.Val} (htok : blkTermOk P U r blks bs = true)
    (ht : stepTerm I env hs bs.bU.term = .ret vals) :
    termOk r bs.exit.dN bs.blkN.terminator bs.bU.term = true := by
  obtain ⟨ops, hU⟩ := stepTerm_ret ht
  have hh : haltOk P r bs = false := by
    cases hh : haltOk P r bs
    · rfl
    · rcases haltOk_term hh with ⟨a, b, h⟩ | ⟨a, l, h⟩ | h <;> rw [hU] at h <;> cases h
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

/-- Like `term_halt`, for `QuietB` caller frames. -/
theorem term_haltB {P : Program} {host : Fe.Host.Host Env World} {S : HSection} {I : ExecutionEnv} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {blks : List BlockSh} {bs : BlockSh}
    {env env₂ : HEnv} {hs hs₂ : Fe.Sonatina.H.State} {o : Fe.Sonatina.H.Outcome} {rest : List Frame} {w : World}
    (htok : blkTermOk P S.module r blks bs = true) (hbody : ExecBody S I env bs.bU.body hs (.cont env₂ hs₂))
    (ht : stepTerm I env₂ hs₂ bs.bU.term = .halt o) (hinv : Inv G s base P b r fr env₂ bs.exit)
    (hbl : b.blocks[fr.block]? = some bs.blkN) (hseg : bs.segs.map (·.1) = carried bs.blkN bs.bU.term)
    (hst : fr.stmt = bs.segs.length) (hq : QuietB rest) (hrel : StRel G s w hs₂) :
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
    · exact stopOk_soundB hh ht hinv hbl hseg hst hq hrel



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


/-! ## C5: helper blocks, checked arithmetic, division/remainder, and multi-U-block chains -/

private theorem lookup_mem_pair {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by simp at h
  | (k', v') :: rest, k, v, h => by
    simp only [List.lookup] at h
    split at h
    · next heq =>
      cases h
      have hkk : k = k' := beq_iff_eq.mp heq
      subst hkk
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem_pair h)

/-- A helper block's terminator against its kind in the plan (`r.helpers`): `Panic(code)` against `evm_revert_word`
    of `Panic`'s selector and `code`; `emptyRevert` against `evm_revert _ 0`. -/
def helperTermOk : Helper → HTerm → Bool
  | .panic code, .revertWord (.imm _ sel) (.imm _ c) => sel == panicSel && c == code
  | .emptyRevert, .base (.evmRevert (.imm _ _) (.imm _ 0)) => true
  | _, _ => false

/-- Every helper block named in `r.helpers` exists in `f` with no phi, no instruction, and the expected terminator. -/
def helpersOk (f : HFunc) (helpers : List (Nat × Helper)) : Bool :=
  helpers.all fun (u, hk) =>
    match f.block? u with
    | some bH => bH.phis.isEmpty && bH.body.isEmpty && helperTermOk hk bH.term
    | none => false

theorem helpersOk_lookup {f : HFunc} {helpers : List (Nat × Helper)} (hok : helpersOk f helpers = true)
    {u : Nat} {hk : Helper} (hl : helpers.lookup u = some hk) :
    ∃ bH, f.block? u = some bH ∧ bH.phis = [] ∧ bH.body = [] ∧ helperTermOk hk bH.term = true := by
  have hmem := lookup_mem_pair hl
  have hall := List.all_eq_true.mp hok (u, hk) hmem
  cases hb : f.block? u with
  | none => simp [hb] at hall
  | some bH =>
    simp only [hb, Bool.and_eq_true, List.isEmpty_iff] at hall
    exact ⟨bH, rfl, hall.1.1, hall.1.2, hall.2⟩

/-- The spec exit corresponding to a helper block's kind. -/
def Helper.specExit : Helper → Exit World
  | .panic code => .panic code
  | .emptyRevert => .revert .empty

def HelperExit (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (m : Machine) (s : InterpState)
    (w : World) (hk : Helper) : Prop :=
  StepExits P host I m s w hk.specExit

theorem helper_stepTerm {I : ExecutionEnv} {env : HEnv} {hs : Fe.Sonatina.H.State} {hk : Helper} {t : HTerm}
    (ht : helperTermOk hk t = true) :
    ∃ o, stepTerm I env hs t = .halt o ∧ OutMatches o hk.specExit := by
  cases hk with
  | panic code =>
    cases t with
    | revertWord s w =>
      cases s with
      | var _ => simp [helperTermOk] at ht
      | imm bits sel =>
        cases w with
        | var _ => simp [helperTermOk] at ht
        | imm bits' c =>
          simp only [helperTermOk, Bool.and_eq_true, beq_iff_eq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          have ho : stepTerm I env hs (.revertWord (.imm bits panicSel) (.imm bits' c)) =
              .halt (.ends (.error (.revert (Fe.Sonatina.H.revertWordData panicSel c)))) := by
            simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
          refine ⟨_, ho, .revert _, rfl, ?_⟩
          rw [revertWordData_panic]
          exact .panic _
    | _ => simp [helperTermOk] at ht
  | emptyRevert =>
    cases t with
    | base bt =>
      cases bt with
      | evmRevert a l =>
        cases a with
        | var _ => simp [helperTermOk] at ht
        | imm bits a0 =>
          cases l with
          | var _ => simp [helperTermOk] at ht
          | imm bits' l0 =>
            cases l0
            · have ho : stepTerm I env hs (.base (.evmRevert (.imm bits a0) (.imm bits' 0))) =
                  .halt (.ends (.error (.revert ByteArray.empty))) := by
                simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
                  Fe.Sonatina.H.Val.word, Fe.Sonatina.H.State.range, Fe.Sonatina.H.State.readBytes,
                  Fe.Sonatina.H.State.cells]
                rfl
              exact ⟨_, ho, .revert .empty, rfl, .revert _⟩
            · simp [helperTermOk] at ht
      | _ => simp [helperTermOk] at ht
    | _ => simp [helperTermOk] at ht

theorem helperTerm_noGoto {I : ExecutionEnv} {env : HEnv} {hs : Fe.Sonatina.H.State} {hk : Helper} {t : HTerm}
    (ht : helperTermOk hk t = true) :
    (∀ dest, stepTerm I env hs t ≠ .goto dest) ∧ (∀ vals, stepTerm I env hs t ≠ .ret vals) := by
  obtain ⟨o, ho, _⟩ := helper_stepTerm (I := I) (env := env) (hs := hs) ht
  exact ⟨fun d h => (by rw [ho] at h; cases h), fun v h => (by rw [ho] at h; cases h)⟩

/-! ### Checked arithmetic and division/remainder relations -/

/-- `oop` is U's overflow-reporting instruction for the checked operator `op` at signedness `sg`. -/
def ovfOpIs : BinOp → Bool → Fe.Sonatina.OvfOp → Bool
  | .add .checked, false, .uaddo => true
  | .add .checked, true, .saddo => true
  | .sub .checked, false, .usubo => true
  | .sub .checked, true, .ssubo => true
  | .mul .checked, false, .umulo => true
  | .mul .checked, true, .smulo => true
  | _, _, _ => false

/-- `bop` is U's division/remainder instruction for `op` at signedness `sg`. -/
def divBinIs : BinOp → Bool → Fe.Sonatina.BinOp → Bool
  | .div .wrapping, false, .evmUdiv => true
  | .div .wrapping, true, .evmSdiv => true
  | .rem, false, .evmUmod => true
  | .rem, true, .evmSmod => true
  | _, _, _ => false

theorem divBinIs_generic {op : BinOp} {sg : Bool} {bop : Fe.Sonatina.BinOp} (h : divBinIs op sg bop = true) :
    bop.generic = false := by
  cases op <;> cases sg <;> cases bop <;> simp_all [divBinIs, Fe.Sonatina.BinOp.generic]

/-- `a` and `b` compare `oy` against `0.i{bits}` (in either order). -/
def eqZeroOperands (bits : Nat) (oy a b : Fe.Sonatina.Operand) : Bool :=
  (opEq a oy && opEq b (.imm bits 0)) || (opEq b oy && opEq a (.imm bits 0))

theorem eqZeroOperands_eval {env : HEnv} {bits q : Nat} {oy a b : Fe.Sonatina.Operand}
    (heq : eqZeroOperands bits oy a b = true) (hy : evalOp env oy = some (.int bits q)) :
    ∃ pa pb, evalOp env a = some (.int bits pa) ∧ evalOp env b = some (.int bits pb) ∧
      Fe.Sonatina.CmpOp.eval .eq bits pa pb = (q == 0) := by
  simp only [eqZeroOperands, Bool.or_eq_true, Bool.and_eq_true] at heq
  rcases heq with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · rw [opEq_eq ha, opEq_eq hb]
    exact ⟨q, 0, hy, rfl, rfl⟩
  · rw [opEq_eq ha, opEq_eq hb]
    refine ⟨0, q, rfl, hy, ?_⟩
    simp only [Fe.Sonatina.CmpOp.eval]
    by_cases h : q = 0 <;> simp [h, eq_comm]

private theorem signed_emod (bits x : Nat) :
    Fe.Sonatina.signed bits x % (2 ^ bits : Int) = (x : Int) % (2 ^ bits : Int) := by
  unfold Fe.Sonatina.signed
  split
  · rfl
  · rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]

theorem stepInst_ovf {ctx : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {oop : Fe.Sonatina.OvfOp} {ox oy : Fe.Sonatina.Operand} {bits p q : Nat}
    (hx : evalOp env ox = some (.int bits p)) (hy : evalOp env oy = some (.int bits q)) :
    stepInst ctx I env st (.base (.ovf oop ox oy)) =
      .ok [.int bits (oop.eval bits p q).1, .int 1 (if (oop.eval bits p q).2 then 1 else 0)] st := by
  have hsum : (match oop with
      | .uaddo | .saddo => Fe.Sonatina.H.binVal st .add (.int bits p) (.int bits q)
      | .usubo | .ssubo => Fe.Sonatina.H.binVal st .sub (.int bits p) (.int bits q)
      | _ => some (.int bits (oop.eval bits p q).1)) = some (.int bits (oop.eval bits p q).1) := by
    cases oop <;>
      simp [Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.Val.isScalar,
        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.BinOp.eval, Fe.Sonatina.OvfOp.eval]
    all_goals try rfl
    · have hw : Fe.Sonatina.wrap bits (p + q : Int) =
          Fe.Sonatina.wrap bits (Fe.Sonatina.signed bits p + Fe.Sonatina.signed bits q) :=
        wrap_congr (by rw [Int.add_emod, ← signed_emod bits p, ← signed_emod bits q, ← Int.add_emod])
      rw [hw]
    · have hw : Fe.Sonatina.wrap bits (p - q : Int) =
          Fe.Sonatina.wrap bits (Fe.Sonatina.signed bits p - Fe.Sonatina.signed bits q) :=
        wrap_congr (by rw [Int.sub_emod, ← signed_emod bits p, ← signed_emod bits q, ← Int.sub_emod])
      rw [hw]
  have hbits : ((Fe.Sonatina.H.Val.int bits p).bits == (Fe.Sonatina.H.Val.int bits q).bits) = true :=
    beq_self_eq_true bits
  simp only [stepInst, hx, hy, Fe.Sonatina.H.Val.isScalar, hbits, ↓reduceIte]
  change (match (match oop with
      | .uaddo | .saddo => Fe.Sonatina.H.binVal st .add (.int bits p) (.int bits q)
      | .usubo | .ssubo => Fe.Sonatina.H.binVal st .sub (.int bits p) (.int bits q)
      | _ => some (.int bits (oop.eval bits p q).1)) with
    | some s => Fe.Sonatina.H.IRes.ok [s, .int 1 (if (oop.eval bits p q).2 then 1 else 0)] st
    | none => Fe.Sonatina.H.IRes.stuck "ill-typed operands") = _
  rw [hsum]

theorem stepInst_divOvf {ctx : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {dop : Fe.Sonatina.H.DivOvfOp} {ox oy : Fe.Sonatina.Operand} {bits p q : Nat}
    (hx : evalOp env ox = some (.int bits p)) (hy : evalOp env oy = some (.int bits q)) :
    stepInst ctx I env st (.divOvf dop ox oy) =
      .ok [.int bits (dop.eval bits p q).1, .int 1 (if (dop.eval bits p q).2 then 1 else 0)] st := by
  simp [stepInst, hx, hy, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
    Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
  rfl

private theorem fitsSigned_eq_fits (bits : Nat) (n : Int) :
    Fe.Sonatina.fitsSigned bits n = (Sem.IntTy.mk bits true).fits n := by
  simp only [Fe.Sonatina.fitsSigned, Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, ite_true]
  by_cases h1 : -(2 ^ (bits - 1) : Int) ≤ n <;> by_cases h2 : n < (2 : Int) ^ (bits - 1) <;>
    simp [h1, h2]

private theorem pattern_of_nat_lt {bits : Nat} {sg : Bool} {k : Nat} (hk : k < 2 ^ bits) :
    (Sem.IntTy.mk bits sg).pattern (k : Int) = k := by
  simp only [Sem.IntTy.pattern]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hk)]
  simp

/-- Checked `add`/`sub`/`mul` on bit patterns agrees with `IntTy.arith` both on success and on overflow. -/
theorem ovfOpIs_rel {W : W} {s : InterpState} {op : BinOp} {sg : Bool} {oop : Fe.Sonatina.OvfOp}
    {bits : Nat} {n m : Int} (hop : ovfOpIs op sg oop = true) (hb : 1 < bits)
    (hn : (Sem.IntTy.mk bits sg).fits n = true) (hm : (Sem.IntTy.mk bits sg).fits m = true) :
    let p := (Sem.IntTy.mk bits sg).pattern n
    let q := (Sem.IntTy.mk bits sg).pattern m
    let (res, ovf) := oop.eval bits p q
    if ovf = false then
      ∃ z, (Sem.IntTy.mk bits sg).arith op n m = .ok z ∧ (Sem.IntTy.mk bits sg).fits z = true ∧
        ValRel W s (.word bits sg) (.int z) (some (.int bits res))
    else
      (Sem.IntTy.mk bits sg).arith op n m = .error (.panic 0x11) := by
  have hb0 : 0 < bits := by omega
  have hpat := int_of_pattern hb0 hn
  have hqat := int_of_pattern hb0 hm
  have hplt : (Sem.IntTy.mk bits sg).pattern n < 2 ^ bits := Sem.IntTy.pattern_lt ⟨bits, sg⟩ n
  have hqlt : (Sem.IntTy.mk bits sg).pattern m < 2 ^ bits := Sem.IntTy.pattern_lt ⟨bits, sg⟩ m
  have h2I : ((2 ^ bits : Nat) : Int) = (2 : Int) ^ bits := by push_cast; rfl
  cases sg <;> cases op <;> cases oop <;> simp only [ovfOpIs, Bool.false_eq_true] at hop
  all_goals try (rename_i ov; cases ov <;> simp only [ovfOpIs, Bool.false_eq_true] at hop)
  · simp only [Bool.false_eq_true, ite_false] at hpat hqat
    simp only [Fe.Sonatina.OvfOp.eval, Sem.IntTy.arith, Sem.IntTy.checked, Sem.IntTy.fits, Sem.IntTy.min,
      Sem.IntTy.max, Bool.false_eq_true, ite_false]
    have hpI : ((Sem.IntTy.mk bits false).pattern n : Int) = n := hpat
    have hqI : ((Sem.IntTy.mk bits false).pattern m : Int) = m := hqat
    have hsum : n + m = (((Sem.IntTy.mk bits false).pattern n + (Sem.IntTy.mk bits false).pattern m : Nat) : Int) := by
      conv_lhs => rw [← hpI, ← hqI]
      push_cast; rfl
    by_cases hovf : (Sem.IntTy.mk bits false).pattern n + (Sem.IntTy.mk bits false).pattern m ≥ 2 ^ bits
    · have hovfI : (2 : Int) ^ bits ≤ n + m := by rw [hsum]; exact_mod_cast hovf
      simp [hovf]
      exact fun _ => hovfI
    · have hltI : n + m < (2 : Int) ^ bits := by rw [hsum]; exact_mod_cast (Nat.lt_of_not_le hovf)
      have hnn : (0 : Int) ≤ n + m := by rw [hsum]; exact Int.natCast_nonneg _
      have hf : decide ((0 : Int) ≤ n + m ∧ n + m ≤ (2 : Int) ^ bits - 1) = true := by
        apply decide_eq_true; omega
      have hres : Fe.Sonatina.wrap bits ((Sem.IntTy.mk bits false).pattern n + (Sem.IntTy.mk bits false).pattern m) =
          (Sem.IntTy.mk bits false).pattern (n + m) := by
        rw [wrap_pattern _ false, hsum]; simp [Nat.cast_add]
      simp only [hovf, decide_false, ↓reduceIte, hf, pure, Except.pure]
      exact ⟨n + m, rfl, hf, rfl, hres, by omega, hf⟩
  · simp only [Bool.false_eq_true, ite_false] at hpat hqat
    simp only [Fe.Sonatina.OvfOp.eval, Sem.IntTy.arith, Sem.IntTy.checked, Sem.IntTy.fits, Sem.IntTy.min,
      Sem.IntTy.max, Bool.false_eq_true, ite_false]
    have hpI : ((Sem.IntTy.mk bits false).pattern n : Int) = n := hpat
    have hqI : ((Sem.IntTy.mk bits false).pattern m : Int) = m := hqat
    have hpltI : ((Sem.IntTy.mk bits false).pattern n : Int) < (2 : Int) ^ bits := by exact_mod_cast hplt
    have hqltI : ((Sem.IntTy.mk bits false).pattern m : Int) < (2 : Int) ^ bits := by exact_mod_cast hqlt
    by_cases hovf : (Sem.IntTy.mk bits false).pattern n < (Sem.IntTy.mk bits false).pattern m
    · have hovfI : ((Sem.IntTy.mk bits false).pattern n : Int) < (Sem.IntTy.mk bits false).pattern m := by
        exact_mod_cast hovf
      simp [hovf]
      intro hle; rw [← hpI, ← hqI] at hle; omega
    · have hgeI : ((Sem.IntTy.mk bits false).pattern m : Int) ≤ (Sem.IntTy.mk bits false).pattern n := by
        exact_mod_cast Nat.le_of_not_lt hovf
      have hf : decide ((0 : Int) ≤ n - m ∧ n - m ≤ (2 : Int) ^ bits - 1) = true := by
        apply decide_eq_true; rw [← hpI, ← hqI]; omega
      have hres : Fe.Sonatina.wrap bits (((Sem.IntTy.mk bits false).pattern n : Int) -
          (Sem.IntTy.mk bits false).pattern m) = (Sem.IntTy.mk bits false).pattern (n - m) := by
        rw [wrap_pattern _ false, hpI, hqI]
      simp only [hovf, decide_false, ↓reduceIte, hf, pure, Except.pure]
      exact ⟨n - m, rfl, hf, rfl, hres, by omega, hf⟩
  · simp only [Bool.false_eq_true, ite_false] at hpat hqat
    simp only [Fe.Sonatina.OvfOp.eval, Sem.IntTy.arith, Sem.IntTy.checked, Sem.IntTy.fits, Sem.IntTy.min,
      Sem.IntTy.max, Bool.false_eq_true, ite_false]
    have hnm : n * m = (((Sem.IntTy.mk bits false).pattern n * (Sem.IntTy.mk bits false).pattern m : Nat) : Int) := by
      conv_lhs => rw [← hpat, ← hqat]
      push_cast; rfl
    by_cases hovf : (Sem.IntTy.mk bits false).pattern n * (Sem.IntTy.mk bits false).pattern m ≥ 2 ^ bits
    · have hovfI : (2 : Int) ^ bits ≤ n * m := by rw [hnm]; exact_mod_cast hovf
      simp [hovf]
      exact fun _ => hovfI
    · have hltI : n * m < (2 : Int) ^ bits := by rw [hnm]; exact_mod_cast (Nat.lt_of_not_le hovf)
      have hnn : (0 : Int) ≤ n * m := by rw [hnm]; exact Int.natCast_nonneg _
      have hf : decide ((0 : Int) ≤ n * m ∧ n * m ≤ (2 : Int) ^ bits - 1) = true := by
        apply decide_eq_true; omega
      have hres : Fe.Sonatina.wrap bits ((Sem.IntTy.mk bits false).pattern n * (Sem.IntTy.mk bits false).pattern m) =
          (Sem.IntTy.mk bits false).pattern (n * m) := by
        rw [wrap_pattern _ false]; simp [hnm, Nat.cast_mul]
      simp only [hovf, decide_false, ↓reduceIte, hf, pure, Except.pure]
      exact ⟨n * m, rfl, hf, rfl, hres, by omega, hf⟩
  · simp only [ite_true] at hpat hqat
    simp only [Fe.Sonatina.OvfOp.eval, Sem.IntTy.arith, Sem.IntTy.checked, hpat, hqat, fitsSigned_eq_fits]
    cases hf : (Sem.IntTy.mk bits true).fits (n + m)
    · simp
    · simp only [↓reduceIte, pure, Except.pure]
      exact ⟨n + m, rfl, hf, rfl, wrap_pattern bits true (n + m), by omega, hf⟩
  · simp only [ite_true] at hpat hqat
    simp only [Fe.Sonatina.OvfOp.eval, Sem.IntTy.arith, Sem.IntTy.checked, hpat, hqat, fitsSigned_eq_fits]
    cases hf : (Sem.IntTy.mk bits true).fits (n - m)
    · simp
    · simp only [↓reduceIte, pure, Except.pure]
      exact ⟨n - m, rfl, hf, rfl, wrap_pattern bits true (n - m), by omega, hf⟩
  · simp only [ite_true] at hpat hqat
    simp only [Fe.Sonatina.OvfOp.eval, Sem.IntTy.arith, Sem.IntTy.checked, hpat, hqat, fitsSigned_eq_fits]
    cases hf : (Sem.IntTy.mk bits true).fits (n * m)
    · simp
    · simp only [↓reduceIte, pure, Except.pure]
      exact ⟨n * m, rfl, hf, rfl, wrap_pattern bits true (n * m), by omega, hf⟩

theorem pattern_eq_zero_iff {bits : Nat} {sg : Bool} {m : Int} (hb : 0 < bits)
    (hm : (Sem.IntTy.mk bits sg).fits m = true) :
    (Sem.IntTy.mk bits sg).pattern m = 0 ↔ m = 0 := by
  have hq := int_of_pattern hb hm
  constructor
  · intro hp
    rw [hp] at hq
    cases sg <;> simp [Fe.Sonatina.signed] at hq <;> exact hq.symm
  · rintro rfl
    simp [Sem.IntTy.pattern]

private theorem natAbs_tmod_lt {a b : Int} (hb : b ≠ 0) : (a.tmod b).natAbs < b.natAbs := by
  have h : (a.tmod b).natAbs = a.natAbs % b.natAbs := by
    cases a with
    | ofNat x =>
      cases b with
      | ofNat y => simp only [Int.ofNat_eq_natCast, ← Int.ofNat_tmod, Int.natAbs_natCast]
      | negSucc y =>
        rw [Int.negSucc_eq, Int.tmod_neg]
        simp only [Int.ofNat_eq_natCast, ← Int.natCast_succ, ← Int.ofNat_tmod, Int.natAbs_neg, Int.natAbs_natCast]
    | negSucc x =>
      cases b with
      | ofNat y =>
        rw [Int.negSucc_eq, Int.neg_tmod]
        simp only [Int.ofNat_eq_natCast, ← Int.natCast_succ, ← Int.ofNat_tmod, Int.natAbs_neg, Int.natAbs_natCast]
      | negSucc y =>
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_tmod, Int.tmod_neg]
        simp only [Int.ofNat_eq_natCast, ← Int.natCast_succ, ← Int.ofNat_tmod, Int.natAbs_neg, Int.natAbs_natCast]
  rw [h]
  exact Nat.mod_lt _ (Int.natAbs_pos.mpr hb)

private theorem natAbs_tdiv_eq (a b : Int) : (a.tdiv b).natAbs = a.natAbs / b.natAbs := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y => simp only [Int.ofNat_eq_natCast, ← Int.ofNat_tdiv, Int.natAbs_natCast]
    | negSucc y =>
      rw [Int.negSucc_eq, Int.tdiv_neg]
      simp only [Int.ofNat_eq_natCast, ← Int.natCast_succ, ← Int.ofNat_tdiv, Int.natAbs_neg, Int.natAbs_natCast]
  | negSucc x =>
    cases b with
    | ofNat y =>
      rw [Int.negSucc_eq, Int.neg_tdiv]
      simp only [Int.ofNat_eq_natCast, ← Int.natCast_succ, ← Int.ofNat_tdiv, Int.natAbs_neg, Int.natAbs_natCast]
    | negSucc y =>
      rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg]
      simp only [Int.ofNat_eq_natCast, ← Int.natCast_succ, ← Int.ofNat_tdiv, Int.natAbs_neg, Int.natAbs_natCast]

/-- Wrapping division / remainder on non-zero bit patterns agrees with `IntTy.arith`. -/
theorem divBinIs_rel {W : W} {s : InterpState} {op : BinOp} {sg : Bool} {bop : Fe.Sonatina.BinOp}
    {bits : Nat} {n m : Int} (hop : divBinIs op sg bop = true) (hb : 1 < bits)
    (hn : (Sem.IntTy.mk bits sg).fits n = true) (hm : (Sem.IntTy.mk bits sg).fits m = true)
    (hq0 : (Sem.IntTy.mk bits sg).pattern m ≠ 0) :
    let p := (Sem.IntTy.mk bits sg).pattern n
    let q := (Sem.IntTy.mk bits sg).pattern m
    ∃ z, (Sem.IntTy.mk bits sg).arith op n m = .ok z ∧ (Sem.IntTy.mk bits sg).fits z = true ∧
      ValRel W s (.word bits sg) (.int z) (some (.int bits (bop.eval bits p q))) := by
  have hb0 : 0 < bits := by omega
  have hm0 : m ≠ 0 := fun h => hq0 ((pattern_eq_zero_iff hb0 hm).mpr h)
  have hpat := int_of_pattern hb0 hn
  have hqat := int_of_pattern hb0 hm
  have hplt : (Sem.IntTy.mk bits sg).pattern n < 2 ^ bits := Sem.IntTy.pattern_lt ⟨bits, sg⟩ n
  have hqlt : (Sem.IntTy.mk bits sg).pattern m < 2 ^ bits := Sem.IntTy.pattern_lt ⟨bits, sg⟩ m
  have h2I : ((2 ^ bits : Nat) : Int) = (2 : Int) ^ bits := by push_cast; rfl
  have h2s : ((2 ^ (bits - 1) : Nat) : Int) = (2 : Int) ^ (bits - 1) := by push_cast; rfl
  cases sg <;> cases op <;> cases bop <;> simp only [divBinIs, Bool.false_eq_true] at hop
  all_goals try (rename_i ov; cases ov <;> simp only [divBinIs, Bool.false_eq_true] at hop)
  · simp only [Bool.false_eq_true, ite_false] at hpat hqat
    simp only [Sem.IntTy.arith, hm0, ↓reduceIte, pure, Except.pure, Fe.Sonatina.BinOp.eval, hq0]
    have hres : n.tdiv m = (((Sem.IntTy.mk bits false).pattern n / (Sem.IntTy.mk bits false).pattern m : Nat) : Int) := by
      conv_lhs => rw [← hpat, ← hqat]
      rw [Int.ofNat_tdiv]
    have hlt : (Sem.IntTy.mk bits false).pattern n / (Sem.IntTy.mk bits false).pattern m < 2 ^ bits :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hplt
    have hf : (Sem.IntTy.mk bits false).fits ((Sem.IntTy.mk bits false).wrap (n.tdiv m)) = true :=
      fits_wrap _ hb0 _
    have hwrap : (Sem.IntTy.mk bits false).wrap (n.tdiv m) = n.tdiv m := by
      rw [hres, Sem.IntTy.wrap, pattern_of_nat_lt hlt]
      simp [Sem.IntTy.ofPattern, Nat.mod_eq_of_lt hlt]
    refine ⟨_, rfl, hf, rfl, ?_, by omega, hf⟩
    rw [hwrap, hres, pattern_of_nat_lt hlt]
  · simp only [Bool.false_eq_true, ite_false] at hpat hqat
    simp only [Sem.IntTy.arith, hm0, ↓reduceIte, pure, Except.pure, Fe.Sonatina.BinOp.eval, hq0]
    have hres : n.tmod m = (((Sem.IntTy.mk bits false).pattern n % (Sem.IntTy.mk bits false).pattern m : Nat) : Int) := by
      conv_lhs => rw [← hpat, ← hqat]
      rw [Int.ofNat_tmod]
    have hlt : (Sem.IntTy.mk bits false).pattern n % (Sem.IntTy.mk bits false).pattern m < 2 ^ bits :=
      Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hq0)) hqlt
    have hf : (Sem.IntTy.mk bits false).fits (n.tmod m) = true := by
      simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ite_false, decide_eq_true_eq]
      have hltI : (((Sem.IntTy.mk bits false).pattern n % (Sem.IntTy.mk bits false).pattern m : Nat) : Int) < (2 : Int) ^ bits := by
        exact_mod_cast hlt
      rw [hres]; omega
    refine ⟨n.tmod m, rfl, hf, rfl, ?_, by omega, hf⟩
    rw [hres, pattern_of_nat_lt hlt]
  · simp only [ite_true] at hpat hqat
    simp only [Sem.IntTy.arith, hm0, ↓reduceIte, pure, Except.pure, Fe.Sonatina.BinOp.eval, hq0, hpat, hqat]
    have hf : (Sem.IntTy.mk bits true).fits ((Sem.IntTy.mk bits true).wrap (n.tdiv m)) = true :=
      fits_wrap _ hb0 _
    refine ⟨_, rfl, hf, rfl, ?_, by omega, hf⟩
    rw [pattern_wrap, wrap_pattern bits true (n.tdiv m)]
  · simp only [ite_true] at hpat hqat
    simp only [Sem.IntTy.arith, hm0, ↓reduceIte, pure, Except.pure, Fe.Sonatina.BinOp.eval, hq0, hpat, hqat]
    have hm_abs : m.natAbs ≤ 2 ^ (bits - 1) := by
      simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, ite_true, decide_eq_true_eq] at hm
      rw [← h2s] at hm; omega
    have hmod_lt : (n.tmod m).natAbs < 2 ^ (bits - 1) :=
      Nat.lt_of_lt_of_le (natAbs_tmod_lt hm0) hm_abs
    have hf : (Sem.IntTy.mk bits true).fits (n.tmod m) = true := by
      simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, ite_true, decide_eq_true_eq]
      rw [← h2s]; omega
    exact ⟨n.tmod m, rfl, hf, rfl, wrap_pattern bits true (n.tmod m), by omega, hf⟩

/-- Checked division (`evm_udivo` / `evm_sdivo`) on non-zero bit patterns agrees with `IntTy.arith (.div .checked)`. -/
theorem divOvf_rel {W : W} {s : InterpState} {sg : Bool} {bits : Nat} {n m : Int} (hb : 1 < bits)
    (hn : (Sem.IntTy.mk bits sg).fits n = true) (hm : (Sem.IntTy.mk bits sg).fits m = true)
    (hq0 : (Sem.IntTy.mk bits sg).pattern m ≠ 0) :
    let dop := if sg then Fe.Sonatina.H.DivOvfOp.sdivo else Fe.Sonatina.H.DivOvfOp.udivo
    let p := (Sem.IntTy.mk bits sg).pattern n
    let q := (Sem.IntTy.mk bits sg).pattern m
    let (res, ovf) := dop.eval bits p q
    if ovf = false then
      ∃ z, (Sem.IntTy.mk bits sg).arith (.div .checked) n m = .ok z ∧ (Sem.IntTy.mk bits sg).fits z = true ∧
        ValRel W s (.word bits sg) (.int z) (some (.int bits res))
    else
      (Sem.IntTy.mk bits sg).arith (.div .checked) n m = .error (.panic 0x11) := by
  have hb0 : 0 < bits := by omega
  have hm0 : m ≠ 0 := fun h => hq0 ((pattern_eq_zero_iff hb0 hm).mpr h)
  have hpat := int_of_pattern hb0 hn
  have hqat := int_of_pattern hb0 hm
  have hplt : (Sem.IntTy.mk bits sg).pattern n < 2 ^ bits := Sem.IntTy.pattern_lt ⟨bits, sg⟩ n
  have hqlt : (Sem.IntTy.mk bits sg).pattern m < 2 ^ bits := Sem.IntTy.pattern_lt ⟨bits, sg⟩ m
  have h2I : ((2 ^ bits : Nat) : Int) = (2 : Int) ^ bits := by push_cast; rfl
  have h2s : ((2 ^ (bits - 1) : Nat) : Int) = (2 : Int) ^ (bits - 1) := by push_cast; rfl
  cases sg
  · simp only [Bool.false_eq_true, ite_false] at hpat hqat
    simp only [Fe.Sonatina.H.DivOvfOp.eval, Fe.Sonatina.BinOp.eval, hq0, beq_false_of_ne hq0, Bool.false_eq_true,
      ↓reduceIte, Sem.IntTy.arith, hm0, Sem.IntTy.checked, ite_false]
    have hres : n.tdiv m = (((Sem.IntTy.mk bits false).pattern n / (Sem.IntTy.mk bits false).pattern m : Nat) : Int) := by
      conv_lhs => rw [← hpat, ← hqat]
      rw [Int.ofNat_tdiv]
    have hlt : (Sem.IntTy.mk bits false).pattern n / (Sem.IntTy.mk bits false).pattern m < 2 ^ bits :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hplt
    have hf : (Sem.IntTy.mk bits false).fits (n.tdiv m) = true := by
      simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ite_false, decide_eq_true_eq]
      have hltI : n.tdiv m < (2 : Int) ^ bits := by rw [hres]; exact_mod_cast hlt
      have hnn : (0 : Int) ≤ n.tdiv m := by rw [hres]; exact Int.natCast_nonneg _
      omega
    simp only [hf, ↓reduceIte, pure, Except.pure]
    refine ⟨n.tdiv m, rfl, hf, rfl, ?_, by omega, hf⟩
    rw [hres, pattern_of_nat_lt hlt]
  · simp only [ite_true] at hpat hqat
    simp only [Fe.Sonatina.H.DivOvfOp.eval, Fe.Sonatina.BinOp.eval, hq0, beq_false_of_ne hq0, Bool.false_or,
      Sem.IntTy.arith, hm0, ↓reduceIte, Sem.IntTy.checked, hpat, hqat, ite_true]
    have h2pow : 2 ^ bits = 2 * 2 ^ (bits - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have h2pos : 2 ≤ 2 ^ (bits - 1) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ bits - 1)
      simpa using this
    have hf_min : n = -(2 ^ (bits - 1) : Int) ∧ m = -1 ↔
        (Sem.IntTy.mk bits true).pattern n = 2 ^ (bits - 1) ∧
          (Sem.IntTy.mk bits true).pattern m = 2 ^ bits - 1 := by
      simp only [Fe.Sonatina.signed] at hpat hqat
      constructor
      · rintro ⟨rfl, rfl⟩
        constructor
        · split at hpat <;> omega
        · split at hqat <;> omega
      · rintro ⟨hp1, hq1⟩
        constructor
        · rw [hp1] at hpat; simp only [Nat.lt_irrefl, ↓reduceIte] at hpat; rw [← hpat, ← h2s, ← h2I]; omega
        · rw [hq1] at hqat
          have hnot : ¬ 2 ^ bits - 1 < 2 ^ (bits - 1) := by omega
          simp only [hnot, ↓reduceIte] at hqat; rw [← hqat, ← h2I]; omega
    have hn_bd : -(2 ^ (bits - 1) : Int) ≤ n ∧ n ≤ 2 ^ (bits - 1) - 1 := by
      simpa [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max] using hn
    have hm_bd : -(2 ^ (bits - 1) : Int) ≤ m ∧ m ≤ 2 ^ (bits - 1) - 1 := by
      simpa [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max] using hm
    have hfits_iff : (Sem.IntTy.mk bits true).fits (n.tdiv m) = false ↔
        n = -(2 ^ (bits - 1) : Int) ∧ m = -1 := by
      simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, ite_true, decide_eq_false_iff_not,
        not_and, not_le]
      constructor
      · intro h
        have hpos_m : m ≠ 1 := by
          rintro rfl; rw [Int.tdiv_one] at h; exact absurd hn_bd.2 (by have := h hn_bd.1; omega)
        have hm1 : m = -1 ∨ 2 ≤ m.natAbs := by omega
        rcases hm1 with rfl | hm2
        · refine ⟨?_, rfl⟩
          rw [Int.tdiv_neg, Int.tdiv_one] at h
          by_contra hne
          have := h (by omega)
          omega
        · exfalso
          have hdiv_abs : (n.tdiv m).natAbs ≤ n.natAbs / 2 := by
            rw [natAbs_tdiv_eq]
            exact Nat.div_le_div_left hm2 (by omega)
          have hn_abs : n.natAbs ≤ 2 ^ (bits - 1) := by rw [← h2s] at hn_bd; omega
          have hhalf : n.natAbs / 2 ≤ 2 ^ (bits - 1) / 2 := Nat.div_le_div_right hn_abs
          have hhalf_lt : 2 ^ (bits - 1) / 2 ≤ 2 ^ (bits - 1) - 1 := by omega
          have hbd1 : -(2 ^ (bits - 1) : Int) ≤ n.tdiv m := by rw [← h2s]; omega
          have hbd2 := h hbd1
          rw [← h2s] at hbd2
          omega
      · rintro ⟨rfl, rfl⟩
        intro _
        rw [Int.tdiv_neg, Int.tdiv_one, Int.neg_neg]
        omega
    by_cases hovf : ((Sem.IntTy.mk bits true).pattern n == 2 ^ (bits - 1) &&
        (Sem.IntTy.mk bits true).pattern m == 2 ^ bits - 1) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hovf
      have hmin := hf_min.mpr hovf
      have hf : (Sem.IntTy.mk bits true).fits (n.tdiv m) = false := hfits_iff.mpr hmin
      simp [hovf, hf]
    · have hnot : ¬ (n = -(2 ^ (bits - 1) : Int) ∧ m = -1) := fun h => by
        have := hf_min.mp h
        apply hovf; simp [this.1, this.2]
      have hf : (Sem.IntTy.mk bits true).fits (n.tdiv m) = true := by
        cases hc : (Sem.IntTy.mk bits true).fits (n.tdiv m)
        · exact absurd (hfits_iff.mp hc) hnot
        · rfl
      have hbf : ((Sem.IntTy.mk bits true).pattern n == 2 ^ (bits - 1) &&
          (Sem.IntTy.mk bits true).pattern m == 2 ^ bits - 1) = false := by
        cases hb' : ((Sem.IntTy.mk bits true).pattern n == 2 ^ (bits - 1) &&
            (Sem.IntTy.mk bits true).pattern m == 2 ^ bits - 1) <;> simp_all
      simp only [hbf, ↓reduceIte, hf, pure, Except.pure]
      exact ⟨n.tdiv m, rfl, hf, rfl, wrap_pattern bits true (n.tdiv m), by omega, hf⟩

theorem stepExits_binary_panic {host : Fe.Host.Host Env World} {I : ExecutionEnv} {fr : Frame} {blk : Block}
    {id v : Nat} {op : BinOp} {x y : Operand} {b : Body} {info : ValueInfo} {t : Sem.IntTy} {n m : Int}
    {code : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨id, .define v (.binary op x y)⟩) (hb : fr.body = b)
    (hinfo : b.values[x.value]? = some info) (hty : intTy? P info.ty = some t)
    (hfx : fr.env[x.value]? = some (some (.int n))) (hfy : fr.env[y.value]? = some (some (.int m)))
    (hfail : t.arith op n m = .error (.panic code)) :
    StepExits P host I ⟨fr :: rest⟩ s w (.panic code) := by
  unfold StepExits
  rw [step_atStmt P host hat]
  have hvt : (fr.valueTy x.value : InterpM Env World TypeId) = pure info.ty :=
    Fold.valueTy_eq (hb ▸ hinfo)
  have hvx : (fr.value x.value : InterpM Env World Value) = pure (.int n) := Fold.value_eq hfx
  have hvy : (fr.value y.value : InterpM Env World Value) = pure (.int m) := Fold.value_eq hfy
  have hbv : (binaryValue P info.ty op (.int n) (.int m) : InterpM Env World Value) =
      Value.int <$> liftHost (Fe.M.panic code) := by
    cases op
    case comp c => simp [Sem.IntTy.arith] at hfail
    all_goals simp [binaryValue, Fold.intTyOf_eq hty, hfail, liftOp]
  simp only [execStatement, statementWork, evalExpr, pure_bind, hvt, hvx, hvy, hbv,
    go_map, go_bind, go_liftHost, Fe.M.exec_bind, Fe.M.exec_panic]

/-! ### Split stages and multi-U-block chains -/

/-- The kind of split transition ending an intermediate U block `u` of an N block's chain. -/
inductive SplitKind where
  | checkedArith (op : BinOp) (oop : Fe.Sonatina.OvfOp) (bits : Nat) (sg : Bool)
      (x y : ValueId) (ox oy : Fe.Sonatina.Operand) (v z ovf : Nat) (zt ovft : Fe.Sonatina.Ty)
      (panicU : Nat)
  | divRem (op : BinOp) (bop : Fe.Sonatina.BinOp) (bits : Nat) (sg : Bool)
      (x y : ValueId) (ox oy : Fe.Sonatina.Operand) (v fz z : Nat) (fzt zt : Fe.Sonatina.Ty)
      (a0 b0 : Fe.Sonatina.Operand) (panicU : Nat)
  | divChecked (bits : Nat) (sg : Bool) (x y : ValueId) (ox oy : Fe.Sonatina.Operand)
      (v fz z ovf : Nat) (fzt zt ovft : Fe.Sonatina.Ty) (a0 b0 : Fe.Sonatina.Operand)
      (panicZeroU midU panicOvfU : Nat) (bMid : HBlock)
  | checkIndex (bits len : Nat) (index : Index) (array : TypeId)
      (cop : Fe.Sonatina.CmpOp) (lhs rhs : Fe.Sonatina.Operand) (z1 : Nat) (z1t : Fe.Sonatina.Ty)
      (z2? : Option (Nat × Fe.Sonatina.Ty)) (panicU : Nat) (panicOnTrue : Bool)

/-- One intermediate split stage of an N block's U-block chain. -/
structure SplitStage where
  u : Nat
  bU : HBlock
  startPos : Nat
  base : Abs
  preSegs : List (Statement × List HStmt)
  preExit : Abs
  splitStmt : Statement
  kind : SplitKind
  nextU : Nat
  nextPos : Nat
  postExit : Abs

/-- The U instruction at the end of `stg.u` that executes the split check. -/
def SplitStage.tailInst (stg : SplitStage) : HStmt :=
  match stg.kind with
  | .checkedArith _ oop _ _ _ _ ox oy _ z ovf zt ovft _ =>
    ⟨[(z, zt), (ovf, ovft)], .base (.ovf oop ox oy)⟩
  | .divRem _ _ _ _ _ _ _ _ _ fz _ fzt _ a0 b0 _ =>
    ⟨[(fz, fzt)], .base (.cmp .eq a0 b0)⟩
  | .divChecked _ _ _ _ _ _ _ fz _ _ fzt _ _ a0 b0 _ _ _ _ =>
    ⟨[(fz, fzt)], .base (.cmp .eq a0 b0)⟩
  | .checkIndex _ _ _ _ cop lhs rhs z1 z1t _ _ _ =>
    ⟨[(z1, z1t)], .base (.cmp cop lhs rhs)⟩

/-- For a 2-instruction `checkIndex` stage, the second instruction (`is_zero`) before `bU.term`. -/
def SplitStage.tailInst2? (stg : SplitStage) : Option HStmt :=
  match stg.kind with
  | .checkIndex _ _ _ _ _ _ _ z1 _ (some (z2, z2t)) _ _ =>
    some ⟨[(z2, z2t)], .base (.isZero (.var z1))⟩
  | _ => none

/-- The U tail instruction(s) at the end of `stg.u` before `bU.term`. -/
def SplitStage.tailInsts (stg : SplitStage) : List HStmt :=
  stg.tailInst :: stg.tailInst2?.toList

theorem SplitStage.tailInsts_ne_nil (stg : SplitStage) : stg.tailInsts ≠ [] := by
  simp [SplitStage.tailInsts]

/-- For `divChecked`, the side block `(midU, .stmt splitStmt.id)` it uses. -/
def SplitStage.sideUsed? (stg : SplitStage) : Option (Nat × SiteSrc) :=
  match stg.kind with
  | .divChecked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ midU _ _ => some (midU, .stmt stg.splitStmt.id)
  | _ => none

/-- For `divRem`, the head instruction at `nextU[0]` completing the division/remainder. -/
def SplitStage.nextHeadInst? (stg : SplitStage) : Option HStmt :=
  match stg.kind with
  | .divRem _ bop _ _ _ _ ox oy _ _ z _ zt _ _ _ => some ⟨[(z, zt)], .base (.bin bop ox oy)⟩
  | _ => none

/-- A chain of U blocks carrying one N block `n`: entry U block `u`, exit U block `exitU`, intermediate split stages
    `stages`, and the remaining statements `tailSegs` from `tailOffset` of `exitBU`. -/
structure ChainSh where
  n : BlockId
  u : Nat
  exitU : Nat
  blkN : Block
  entryBU : HBlock
  exitBU : HBlock
  base : Abs
  stages : List SplitStage
  tailOffset : Nat
  tailBase : Abs
  tailSegs : List (Statement × List HStmt)
  exit : Abs
  assertMsgAlloc? : Option Nat := none
  termTag? : Option (Nat × Fe.Sonatina.Ty × Nat) := none

def ChainSh.entryBlockSh (cs : ChainSh) : BlockSh :=
  ⟨cs.n, cs.u, cs.blkN, cs.entryBU, cs.base, [], cs.exit⟩

def ChainSh.stmtList (cs : ChainSh) : List Statement :=
  (cs.stages.flatMap fun s => s.preSegs.map (·.1) ++ [s.splitStmt]) ++ cs.tailSegs.map (·.1)

def ChainSh.exitBlockSh (cs : ChainSh) : BlockSh :=
  ⟨cs.n, cs.exitU, cs.blkN, cs.exitBU, cs.base, cs.stmtList.map (·, []), cs.exit⟩

def ChainSh.usedSides (cs : ChainSh) : List (Nat × SiteSrc) :=
  cs.stages.filterMap (·.sideUsed?)

def headAbsChain (cs : ChainSh) : Abs := cs.base

def preAbsChain (r : FnRec) (cs : ChainSh) : Abs := preAbs r cs.entryBlockSh

def chainEdgeOk (r : FnRec) (blks : List ChainSh) (cs : ChainSh) (t : Successor) (d : Nat) : Bool :=
  edgeOkFrom r cs.exitU cs.exit (blks.map (·.entryBlockSh)) t d

/-- Helper for `matchEnum` / `br_table`: a single case `(cN, (oK, dK))` matches when `oK` is an immediate of
    `cN.variant` and the edge from `cs.exit` augmented with `(u, cN.variant)` is accepted. -/
def enumCaseOk (r : FnRec) (blks : List ChainSh) (cs : ChainSh) (u : Nat)
    (cN : MatchCase) (cU : Fe.Sonatina.Operand × Nat) : Bool :=
  match cU with
  | (.imm _ k, dK) =>
    k == cN.variant &&
      edgeOkFrom r cs.exitU { cs.exit with tags := (u, cN.variant) :: cs.exit.tags } (blks.map (·.entryBlockSh)) cN.target dK
  | _ => false

def chainTermOk (P : Program) (b : Body) (U : HModule) (r : FnRec) (blks : List ChainSh) (cs : ChainSh) : Bool :=
  if cs.assertMsgAlloc?.isSome then true else
  match cs.termTag? with
  | some (tv, _, u) =>
    match cs.blkN.terminator, cs.exitBU.term with
    | .matchEnum op _ cases def_, .base (.brTable (.var tv') dU casesU) =>
      match cs.exit.cls op.value with
      | some (.enum vs) =>
        tv == tv' && !cs.exit.dU.contains tv && valIs r op.value (some (.var u)) &&
        ((b.values[op.value]?).bind fun vi => P.types[vi.ty]?).isSome &&
        cases.size == casesU.length &&
        (cases.toList.zip casesU).all (fun p => enumCaseOk r blks cs u p.1 p.2) &&
        match def_, dU with
        | some tDef, some dDef => chainEdgeOk r blks cs tDef dDef
        | none, _ => (List.range vs.length).all fun k => cases.any (·.variant == k)
        | _, _ => false
      | _ => false
    | _, _ => false
  | none =>
    match cs.blkN.terminator, cs.exitBU.term with
    | .return _, .base (.ret _) => termOk r cs.exit.dN cs.blkN.terminator cs.exitBU.term
    | .goto t, .base (.jump d) => chainEdgeOk r blks cs t d
    | .branch c t e, .base (.br o nz z) =>
      condOk r cs.exit c.value o &&
        match o with
        | .imm _ x => if x != 0 then chainEdgeOk r blks cs t nz else chainEdgeOk r blks cs e z
        | .var _ => chainEdgeOk r blks cs t nz && chainEdgeOk r blks cs e z
    | .unreachable, .base .unreachable => endsNoRet U cs.exitBU.body
    | _, _ => haltOk P r cs.exitBlockSh || stopOk P r cs.exitBlockSh

/-- Check a `checkedArith` split at `(bU, pos)` ending `u` with `br ovf panicU uNext`. -/
def splitCheckedOk (P : Program) (b : Body) (r : FnRec) (bU : HBlock) (uNext : Nat)
    (a : Abs) (st : Statement) (i : HStmt) : Option (SplitKind × Abs) :=
  match st.kind, i with
  | .define v (.binary op x y), ⟨[(z, zt), (ovf, ovft)], .base (.ovf oop ox oy)⟩ =>
    (b.values[x.value]?).bind fun info =>
    (intTy? P info.ty).bind fun ⟨bits, sg⟩ =>
    match bU.term with
    | .base (.br (.var cv) panicU dNext) =>
      if 1 < bits ∧ ovfOpIs op sg oop = true ∧ a.cls x.value = some (.word bits sg) ∧
          a.cls y.value = some (.word bits sg) ∧ valIs r x.value (some ox) = true ∧
          valIs r y.value (some oy) = true ∧ v < b.values.size ∧
          valClass P b v = some (.word bits sg) ∧ z ∉ a.dU ∧ ovf ∉ a.dU ∧ ovf ≠ z ∧
          valIs r v (some (.var z)) = true ∧ cv = ovf ∧ dNext = uNext ∧
          r.helpers.lookup panicU = some (.panic 0x11) then
        some (.checkedArith op oop bits sg x.value y.value ox oy v z ovf zt ovft panicU,
          { a with dN := (v, .word bits sg) :: a.dN, dU := z :: ovf :: a.dU })
      else none
    | _ => none
  | _, _ => none

/-- Check a `divRem` (`div .wrapping` or `rem`) split across `(bU, bUNext[0])`. -/
def splitDivRemOk (P : Program) (b : Body) (r : FnRec) (bU : HBlock) (uNext : Nat) (a : Abs)
    (st : Statement) (i1 i2 : HStmt) : Option (SplitKind × Abs) :=
  match st.kind, i1, i2 with
  | .define v (.binary op x y), ⟨[(fz, fzt)], .base (.cmp .eq a0 b0)⟩,
      ⟨[(z, zt)], .base (.bin bop ox oy)⟩ =>
    (b.values[x.value]?).bind fun info =>
    (intTy? P info.ty).bind fun ⟨bits, sg⟩ =>
    match bU.term with
    | .base (.br (.var cv) panicU dNext) =>
      if 1 < bits ∧ divBinIs op sg bop = true ∧ eqZeroOperands bits oy a0 b0 = true ∧
          a.cls x.value = some (.word bits sg) ∧ a.cls y.value = some (.word bits sg) ∧
          valIs r x.value (some ox) = true ∧ valIs r y.value (some oy) = true ∧
          v < b.values.size ∧ valClass P b v = some (.word bits sg) ∧
          fz ∉ a.dU ∧ z ∉ a.dU ∧ z ≠ fz ∧ valIs r v (some (.var z)) = true ∧
          cv = fz ∧ dNext = uNext ∧ r.helpers.lookup panicU = some (.panic 0x12) then
        some (.divRem op bop bits sg x.value y.value ox oy v fz z fzt zt a0 b0 panicU,
          { a with dN := (v, .word bits sg) :: a.dN, dU := z :: fz :: a.dU })
      else none
    | _ => none
  | _, _, _ => none

/-- Check a `divChecked` (`div .checked`) split across `bU` and side block `bMid`. -/
def splitDivCheckedOk (P : Program) (b : Body) (r : FnRec) (bU : HBlock) (uMid : Nat) (bMid : HBlock)
    (uNext : Nat) (a : Abs) (st : Statement) (i1 : HStmt) : Option (SplitKind × Abs) :=
  match st.kind, i1 with
  | .define v (.binary (.div .checked) x y), ⟨[(fz, fzt)], .base (.cmp .eq a0 b0)⟩ =>
    (b.values[x.value]?).bind fun info =>
    (intTy? P info.ty).bind fun ⟨bits, sg⟩ =>
    match bU.term, bMid.body, bMid.term with
    | .base (.br (.var cv1) panicZeroU dMid),
      [⟨[(z, zt), (ovf, ovft)], .divOvf dop ox oy⟩],
      .base (.br (.var cv2) panicOvfU dNext) =>
      if 1 < bits ∧ bMid.phis.isEmpty ∧ dop = (if sg then .sdivo else .udivo) ∧
          eqZeroOperands bits oy a0 b0 = true ∧
          a.cls x.value = some (.word bits sg) ∧ a.cls y.value = some (.word bits sg) ∧
          valIs r x.value (some ox) = true ∧ valIs r y.value (some oy) = true ∧
          v < b.values.size ∧ valClass P b v = some (.word bits sg) ∧
          fz ∉ a.dU ∧ z ∉ a.dU ∧ ovf ∉ a.dU ∧ z ≠ fz ∧ ovf ≠ z ∧ ovf ≠ fz ∧
          valIs r v (some (.var z)) = true ∧
          cv1 = fz ∧ dMid = uMid ∧ cv2 = ovf ∧ dNext = uNext ∧
          r.helpers.lookup panicZeroU = some (.panic 0x12) ∧
          r.helpers.lookup panicOvfU = some (.panic 0x11) then
        some (.divChecked bits sg x.value y.value ox oy v fz z ovf fzt zt ovft a0 b0 panicZeroU uMid panicOvfU bMid,
          { a with dN := (v, .word bits sg) :: a.dN, dU := z :: ovf :: fz :: a.dU })
      else none
    | _, _, _ => none
  | _, _ => none

/-- Decompose `(cop, lhs, rhs)` of a `checkIndex` bounds check into `(isLt, bits, len, idxOp)` where `isLt = true`
    when `cop lhs rhs` evaluates `idx < len`, and `false` when it evaluates `!(idx < len)`. -/
def checkIndexOperands? :
    Fe.Sonatina.CmpOp → Fe.Sonatina.Operand → Fe.Sonatina.Operand → Option (Bool × Nat × Nat × Fe.Sonatina.Operand)
  | .lt, idxOp, .imm bits len => some (true, bits, len, idxOp)
  | .gt, .imm bits len, idxOp => some (true, bits, len, idxOp)
  | .ge, idxOp, .imm bits len => some (false, bits, len, idxOp)
  | .le, .imm bits len, idxOp => some (false, bits, len, idxOp)
  | _, _, _ => none

/-- Check that `index` corresponds to U operand `op` at unsigned integer width `1 < bits`. -/
def indexCheckOp? (r : FnRec) (a : Abs) (bits : Nat) : Index → Fe.Sonatina.Operand → Bool
  | .value idx, op => 1 < bits && a.cls idx == some (.word bits false) && valIs r idx (some op)
  | .const k, .imm bits' k' => 1 < bits && bits' == bits && k' == k
  | _, _ => false

/-- Check a 1- or 2-instruction `checkIndex` split ending `u` with `br cond ...` and panic `0x32`. -/
def splitCheckIndexOk (P : Program) (r : FnRec) (bU : HBlock) (uNext : Nat)
    (a : Abs) (st : Statement) (i1 : HStmt) (i2? : Option HStmt) : Option (SplitKind × Abs) :=
  match st.kind, i1 with
  | .checkIndex index array, ⟨[(z1, z1t)], .base (.cmp cop lhs rhs)⟩ =>
    (P.types[array]?).bind fun tinfo =>
    match tinfo.kind, checkIndexOperands? cop lhs rhs with
    | .array _ arrLen, some (isLt, bits, len, idxOp) =>
      match bU.term, i2? with
      | .base (.br (.var cv) tDest eDest), none =>
        let panicOnTrue := !isLt
        let (panicU, dNext) := if panicOnTrue then (tDest, eDest) else (eDest, tDest)
        if len = arrLen ∧ indexCheckOp? r a bits index idxOp = true ∧
            z1 ∉ a.dU ∧ cv = z1 ∧ dNext = uNext ∧ r.helpers.lookup panicU = some (.panic 0x32) then
          some (.checkIndex bits len index array cop lhs rhs z1 z1t none panicU panicOnTrue,
            { a with dU := z1 :: a.dU })
        else none
      | .base (.br (.var cv) tDest eDest), some ⟨[(z2, z2t)], .base (.isZero (.var z1'))⟩ =>
        let panicOnTrue := isLt
        let (panicU, dNext) := if panicOnTrue then (tDest, eDest) else (eDest, tDest)
        if len = arrLen ∧ indexCheckOp? r a bits index idxOp = true ∧
            z1 ∉ a.dU ∧ z2 ∉ a.dU ∧ z2 ≠ z1 ∧ z1' = z1 ∧ cv = z2 ∧ dNext = uNext ∧
            r.helpers.lookup panicU = some (.panic 0x32) then
          some (.checkIndex bits len index array cop lhs rhs z1 z1t (some (z2, z2t)) panicU panicOnTrue,
            { a with dU := z2 :: z1 :: a.dU })
        else none
      | _, _ => none
    | _, _ => none
  | _, _ => none

/-! ### Soundness of `ChainSh` terminators and splits -/

private theorem variants_get?_lt :
    ∀ {vs : Variants} {tag : Nat} {fs : Fields}, vs.get? tag = some fs → tag < vs.length
  | .vnil, _, _, h => by cases h
  | .vcons _ _, 0, _, _ => by simp [Variants.length]
  | .vcons _ vs, k + 1, _, h => by
    have := variants_get?_lt (vs := vs) (tag := k) h
    simp [Variants.length]; omega

private theorem valRel_enum_inv {G : W} {s : InterpState} {vs : Variants} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel G s (.enum vs) x h) :
    ∃ tag xs tb hfs fs, x = .variant tag xs ∧ h = some (.agg [.int tb tag, .agg hfs]) ∧
      vs.get? tag = some fs ∧ FieldsRel G s fs xs.toList hfs := by
  cases h with
  | none => cases x with | ref r => cases r <;> exact False.elim hr | _ => exact False.elim hr
  | some v => cases x with
    | ref r => cases r <;> cases v <;> exact False.elim hr
    | variant tag xs => cases v with
      | agg hs =>
        obtain ⟨tb, hfs, rfl, hvr⟩ := hr
        obtain ⟨fs, hget, hfr⟩ := variantsRel_iff.mp hvr
        exact ⟨tag, xs, tb, hfs, fs, rfl, rfl, hget, hfr⟩
      | _ => exact False.elim hr
    | _ => cases v <;> exact False.elim hr

private theorem brTable_cases_eval {r : FnRec} {blks : List ChainSh} {cs : ChainSh} {u : Nat}
    {env : HEnv} {hs : Fe.Sonatina.H.State} :
    ∀ {casesN : List MatchCase} {casesU : List (Fe.Sonatina.Operand × Nat)},
    casesN.length = casesU.length →
    (casesN.zip casesU).all (fun p => enumCaseOk r blks cs u p.1 p.2) = true →
    ∃ vals, casesU.mapM (Fe.Sonatina.H.caseEval hs.word env) = some vals ∧
      ∀ tag,
        (match vals.find? (·.1 == tag), casesN.find? (·.variant == tag) with
         | some (_, d), some cN =>
           cN.variant = tag ∧
           edgeOkFrom r cs.exitU { cs.exit with tags := (u, tag) :: cs.exit.tags }
             (blks.map (·.entryBlockSh)) cN.target d = true
         | none, none => True
         | _, _ => False)
  | [], [], _, _ => ⟨[], rfl, fun _ => trivial⟩
  | cN :: cNs, (oK, dK) :: cUs, hlen, hall => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hhead, hrest⟩ := hall
    unfold enumCaseOk at hhead
    cases oK with
    | var _ => simp at hhead
    | imm bits k =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hhead
      obtain ⟨rfl, hedge⟩ := hhead
      obtain ⟨vals, hmap, hfind⟩ := brTable_cases_eval (env := env) (hs := hs) hlen hrest
      refine ⟨(cN.variant, dK) :: vals, ?_, fun tag => ?_⟩
      · rw [List.mapM_cons]
        simp only [Fe.Sonatina.H.caseEval, evalOp, Fe.Sonatina.H.scalarWord,
          Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hmap,
          Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def, ↓reduceIte]
      · by_cases hEq : cN.variant = tag
        · subst hEq
          simp [List.find?_cons, hedge]
        · have hne : (cN.variant == tag) = false := beq_false_of_ne hEq
          simp only [List.find?_cons, hne]
          exact hfind tag
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen

private theorem inv_add_tag {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {a : Abs} {u k tb : Nat} {hfs : List Fe.Sonatina.H.Val}
    (hinv : Inv G s base P b r fr env a) (hu : u ∈ a.dU) (he : env[u]? = some (.agg [.int tb k, .agg hfs])) :
    Inv G s base P b r fr env { a with tags := (u, k) :: a.tags } :=
  ⟨hinv.work, hinv.pending, hinv.borrows, hinv.sessions, hinv.vals, hinv.rho, hinv.roots, hinv.varsIn,
    hinv.body, hinv.flags, hinv.envSize, hinv.baseLe, hinv.written, hinv.spent, hinv.extIn, hinv.extSnaps,
    fun u' k' ht => by
      rcases List.mem_cons.mp ht with hEq | hOld
      · cases hEq; exact ⟨hu, tb, hfs, he⟩
      · exact hinv.tags u' k' hOld⟩

theorem chain_term_goto {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {U : HModule} {blks : List ChainSh}
    {cs : ChainSh} {hs : Fe.Sonatina.H.State} {dest : Nat} {rest : List Frame} {w : World}
    (htok : chainTermOk P b U r blks cs = true) (hnoA : cs.assertMsgAlloc? = none)
    (htag : ∀ tv ty u, cs.termTag? = some (tv, ty, u) →
      ∀ tb tag hfs, env[u]? = some (.agg [.int tb tag, .agg hfs]) → env[tv]? = some (.int tb tag))
    (hblks : ∀ ct ∈ blks, b.blocks[ct.n]? = some ct.blkN ∧
      blockPhisOk b r ct.n ct.u ct.blkN ct.entryBU ct.base = true)
    (hat : AtTerm fr cs.blkN) (hinv : Inv G s base P b r fr env cs.exit)
    (ht : stepTerm I env hs cs.exitBU.term = .goto dest) :
    ∃ ct ∈ blks, ∃ fr', dest = ct.u ∧ fr'.block = ct.n ∧ fr'.stmt = 0 ∧
      StepTo P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧
      ∀ structs env₁, Fe.Sonatina.H.enter structs env (some cs.exitU) ct.entryBU = some env₁ →
        Inv G s base P b r fr' env₁ (headAbsChain ct) := by
  have hfb := hinv.body
  have hblksE : ∀ bt ∈ blks.map (·.entryBlockSh), b.blocks[bt.n]? = some bt.blkN ∧
      blockPhisOk b r bt.n bt.u bt.blkN bt.bU bt.base = true := by
    intro bt hbt
    obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hbt
    exact hblks ct hct
  unfold chainTermOk at htok; simp only [hnoA, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at htok
  cases htg : cs.termTag? with
  | some p =>
    rcases p with ⟨tv, ty, u⟩
    rw [htg] at htok
    cases hN : cs.blkN.terminator <;> simp only [hN] at htok <;> try cases htok
    next op enumTy casesN def_ =>
    cases hU : cs.exitBU.term <;> simp only [hU] at htok <;> try cases htok
    next bt =>
    cases bt <;> try cases htok
    next sOp dU casesU =>
    cases sOp <;> try cases htok
    next tv' =>
    cases hcls : cs.exit.cls op.value <;> simp only [hcls] at htok <;> try cases htok
    next cl =>
    cases cl <;> try cases htok
    next vs =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isSome_iff_exists,
      Option.bind_eq_some_iff] at htok
    obtain ⟨⟨⟨⟨⟨⟨rfl, htvNotIn⟩, hvalOp⟩, ⟨tinfo, vinfo, hvi, hti⟩⟩, hlen⟩, hcasesAll⟩, hdefOk⟩ := htok
    have hvalEq := valIs_eq hvalOp
    obtain ⟨x, hx, hrx⟩ := hinv.vals op.value (.enum vs) hcls
    rw [hvalEq, Option.bind_some] at hrx
    obtain ⟨tag, xs, tb, hfs, fs, rfl, heu, hget, _⟩ := valRel_enum_inv hrx
    have htvEv : env[tv]? = some (.int tb tag) := htag tv ty u htg tb tag hfs heu
    have huIn : u ∈ cs.exit.dU := hinv.rho op.value (.enum vs) hcls u hvalEq
    obtain ⟨vals, hmap, hfind⟩ := brTable_cases_eval (env := env) (hs := hs) (by simpa using hlen) hcasesAll
    rw [hU] at ht
    simp only [stepTerm, evalOp, htvEv, hmap, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
    have hfSpec := hfind tag
    have hfindArr : casesN.find? (·.variant == tag) = casesN.toList.find? (·.variant == tag) := by
      simpa using (Array.find?_toList (xs := casesN) (p := fun x => x.variant == tag)).symm
    cases hvF : vals.find? (·.1 == tag) with
    | some p =>
      rcases p with ⟨k0, d0⟩
      rw [hvF] at hfSpec ht
      simp only [Option.map_some] at ht
      change TRes.goto d0 = TRes.goto dest at ht
      cases ht
      cases hcF : casesN.toList.find? (·.variant == tag) with
      | none => rw [hcF] at hfSpec; exact hfSpec.elim
      | some cN =>
        rw [hcF] at hfSpec
        obtain ⟨hcVar, hedge⟩ := hfSpec
        have hinvTag := inv_add_tag hinv huIn heu
        obtain ⟨bt, hbt, vsArgs, hn, hu, hsz, hvs, ha, hpb, hinvT⟩ := edge_jump_data_from hinvTag hedge hblksE
        obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hbt
        dsimp only [ChainSh.entryBlockSh] at hn hu hsz hpb hinvT
        obtain ⟨hbl, -⟩ := hblks ct hct
        refine ⟨ct, hct, fr.jumpArgs ct.n ct.blkN.params.toList vsArgs, hu.symm, rfl, rfl, ?_, hinvT⟩
        rw [hn]
        exact stepTo_matchEnum P host I hat hN hx (by rw [hfb]; exact hvi) hti
          (by rw [hfindArr, hcF]; rfl) (by rw [hfb, ← hn]; exact hbl) hsz hpb hvs ha
    | none =>
      rw [hvF] at hfSpec ht
      cases hcF : casesN.toList.find? (·.variant == tag) with
      | some cN => rw [hcF] at hfSpec; exact hfSpec.elim
      | none =>
        cases def_ with
        | none =>
          simp only [List.all_eq_true, List.mem_range] at hdefOk
          have hany := hdefOk tag (variants_get?_lt hget)
          rw [Array.any_eq_true] at hany
          obtain ⟨i, hi, heq⟩ := hany
          have hmem : casesN[i] ∈ casesN.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
          exact absurd (List.find?_eq_none.mp hcF casesN[i] hmem) (by simp [heq])
        | some tDef =>
          cases dU with
          | none => simp at hdefOk
          | some dDef =>
            simp only [Option.map_none] at ht
            change TRes.goto dDef = TRes.goto dest at ht
            cases ht
            obtain ⟨bt, hbt, vsArgs, hn, hu, hsz, hvs, ha, hpb, hinvT⟩ := edge_jump_data_from hinv hdefOk hblksE
            obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hbt
            dsimp only [ChainSh.entryBlockSh] at hn hu hsz hpb hinvT
            obtain ⟨hbl, -⟩ := hblks ct hct
            refine ⟨ct, hct, fr.jumpArgs ct.n ct.blkN.params.toList vsArgs, hu.symm, rfl, rfl, ?_, hinvT⟩
            rw [hn]
            exact stepTo_matchEnum P host I hat hN hx (by rw [hfb]; exact hvi) hti
              (by rw [hfindArr, hcF]; rfl) (by rw [hfb, ← hn]; exact hbl) hsz hpb hvs ha
  | none =>
    simp only [htg] at htok
    split at htok
    · next hU =>
      rw [hU] at ht
      simp only [stepTerm] at ht
      split at ht <;> cases ht
    · next t d hN hU =>
      rw [hU] at ht
      simp only [stepTerm, TRes.goto.injEq] at ht
      subst ht
      obtain ⟨bt, hbt, vs, hn, hu, hsz, hvs, ha, hpb, hinvT⟩ := edge_jump_data_from hinv htok hblksE
      obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hbt
      dsimp only [ChainSh.entryBlockSh] at hn hu hsz hpb hinvT
      obtain ⟨hbl, -⟩ := hblks ct hct
      refine ⟨ct, hct, fr.jumpArgs ct.n ct.blkN.params.toList vs, hu.symm, rfl, rfl, ?_, hinvT⟩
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
          have hedge : chainEdgeOk r blks cs (if bb then t else e) (if bb then nz else z) = true := by
            cases o with
            | imm bits x0 =>
              simp only [evalOp, Option.some.injEq, Fe.Sonatina.H.Val.int.injEq] at hev
              obtain ⟨-, rfl⟩ := hev
              cases bb <;> simpa using hedges
            | var k =>
              simp only [Bool.and_eq_true] at hedges
              cases bb <;> simp [hedges.1, hedges.2]
          obtain ⟨bt, hbt, vs, hn, hu, hsz, hvs, ha, hpb, hinvT⟩ := edge_jump_data_from hinv hedge hblksE
          obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hbt
          dsimp only [ChainSh.entryBlockSh] at hn hu hsz hpb hinvT
          obtain ⟨hbl, -⟩ := hblks ct hct
          refine ⟨ct, hct, fr.jumpArgs ct.n ct.blkN.params.toList vs, hd.trans hu.symm, rfl, rfl, ?_, hinvT⟩
          rw [hn]
          exact stepTo_branch P host I hat hN hx (by rw [hfb, ← hn]; exact hbl) hsz hpb hvs ha
      · cases hcls
    · next hU =>
      rw [hU] at ht
      simp only [stepTerm] at ht
      cases ht
    · obtain ⟨h1, h2, h3, h4⟩ := stepTerm_goto ht
      rcases Bool.or_eq_true_iff.mp htok with hh | hh
      · rcases haltOk_term hh with ⟨a, b', hU⟩ | ⟨a, l, hU⟩ | hU
        · exact absurd hU (h1 a b')
        · exact absurd hU (h2 a l)
        · exact absurd hU h3
      · obtain ⟨o, hU⟩ := stopOk_term hh
        exact absurd hU (h4 o)

theorem chain_term_ret {P : Program} {b : Body} {U : HModule} {r : FnRec} {blks : List ChainSh} {cs : ChainSh}
    {I : ExecutionEnv} {env : HEnv} {hs : Fe.Sonatina.H.State} {vals : List Fe.Sonatina.H.Val}
    (htok : chainTermOk P b U r blks cs = true) (hnoA : cs.assertMsgAlloc? = none) (ht : stepTerm I env hs cs.exitBU.term = .ret vals) :
    termOk r cs.exit.dN cs.blkN.terminator cs.exitBU.term = true := by
  obtain ⟨ops, hU⟩ := stepTerm_ret ht
  have hh : haltOk P r cs.exitBlockSh = false := by
    cases hh : haltOk P r cs.exitBlockSh
    · rfl
    · rcases haltOk_term hh with ⟨a, b', h⟩ | ⟨a, l, h⟩ | h <;>
        dsimp only [ChainSh.exitBlockSh] at h <;> rw [hU] at h <;> cases h
  have hs : stopOk P r cs.exitBlockSh = false := by
    cases hs : stopOk P r cs.exitBlockSh
    · rfl
    · obtain ⟨o, h⟩ := stopOk_term hs
      dsimp only [ChainSh.exitBlockSh] at h
      rw [hU] at h
      cases h
  unfold chainTermOk at htok; simp only [hnoA, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at htok
  cases htg : cs.termTag? with
  | some p =>
    rcases p with ⟨tv, ty, u⟩
    rw [htg, hU] at htok
    cases cs.blkN.terminator <;> simp at htok
  | none =>
    rw [htg] at htok
    dsimp only [ChainSh.exitBlockSh] at hh hs htok ⊢
    rw [hU] at htok ⊢
    cases hN : cs.blkN.terminator <;> simp only [hN] at htok ⊢
    all_goals
      first
      | exact htok
      | (rcases Bool.or_eq_true_iff.mp htok with hc | hc <;> simp_all)

private theorem chain_termTag_noHalt {P : Program} {b : Body} {U : HModule} {r : FnRec} {blks : List ChainSh}
    {cs : ChainSh} {I : ExecutionEnv} {G : W} {s : InterpState} {base : Nat} {fr : Frame}
    {env : HEnv} {hs : Fe.Sonatina.H.State} {o : Fe.Sonatina.H.Outcome} {tv : Nat} {ty : Fe.Sonatina.Ty} {u : Nat}
    (htok : chainTermOk P b U r blks cs = true) (hnoA : cs.assertMsgAlloc? = none)
    (htg : cs.termTag? = some (tv, ty, u))
    (htag : ∀ tb tag hfs, env[u]? = some (.agg [.int tb tag, .agg hfs]) → env[tv]? = some (.int tb tag))
    (hinv : Inv G s base P b r fr env cs.exit)
    (ht : stepTerm I env hs cs.exitBU.term = .halt o) : False := by
  unfold chainTermOk at htok; simp only [hnoA, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, htg] at htok
  cases hN : cs.blkN.terminator <;> simp only [hN] at htok <;> try cases htok
  next op enumTy casesN def_ =>
  cases hU : cs.exitBU.term <;> simp only [hU] at htok <;> try cases htok
  next bt =>
  cases bt <;> try cases htok
  next sOp dU casesU =>
  cases sOp <;> try cases htok
  next tv' =>
  cases hcls : cs.exit.cls op.value <;> simp only [hcls] at htok <;> try cases htok
  next cl =>
  cases cl <;> try cases htok
  next vs =>
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isSome_iff_exists,
    Option.bind_eq_some_iff] at htok
  obtain ⟨⟨⟨⟨⟨⟨rfl, _⟩, hvalOp⟩, _⟩, hlen⟩, hcasesAll⟩, hdefOk⟩ := htok
  have hvalEq := valIs_eq hvalOp
  obtain ⟨x, hx, hrx⟩ := hinv.vals op.value (.enum vs) hcls
  rw [hvalEq, Option.bind_some] at hrx
  obtain ⟨tag, xs, tb, hfs, fs, rfl, heu, hget, _⟩ := valRel_enum_inv hrx
  have htvEv : env[tv]? = some (.int tb tag) := htag tb tag hfs heu
  obtain ⟨vals, hmap, hfind⟩ := brTable_cases_eval (env := env) (hs := hs) (by simpa using hlen) hcasesAll
  rw [hU] at ht
  simp only [stepTerm, evalOp, htvEv, hmap, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
    Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
  have hfSpec := hfind tag
  cases hvF : vals.find? (·.1 == tag) with
  | some p => rw [hvF] at ht; cases ht
  | none =>
    rw [hvF] at hfSpec ht
    cases hcF : casesN.toList.find? (·.variant == tag) with
    | some _ => rw [hcF] at hfSpec; exact hfSpec.elim
    | none =>
      cases def_ with
      | none =>
        simp only [List.all_eq_true, List.mem_range] at hdefOk
        have hany := hdefOk tag (variants_get?_lt hget)
        rw [Array.any_eq_true] at hany
        obtain ⟨i, hi, heq⟩ := hany
        have hmem : casesN[i] ∈ casesN.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
        exact absurd (List.find?_eq_none.mp hcF casesN[i] hmem) (by simp [heq])
      | some _ =>
        cases dU with
        | none => simp at hdefOk
        | some _ => simp at ht

theorem chain_term_halt {P : Program} {host : Fe.Host.Host Env World} {S : HSection} {I : ExecutionEnv} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {blks : List ChainSh} {cs : ChainSh}
    {env env₂ : HEnv} {hs hs₂ : Fe.Sonatina.H.State} {o : Fe.Sonatina.H.Outcome} {rest : List Frame} {w : World}
    (htok : chainTermOk P b S.module r blks cs = true) (hnoA : cs.assertMsgAlloc? = none)
    (htag : ∀ tv ty u, cs.termTag? = some (tv, ty, u) →
      ∀ tb tag hfs, env₂[u]? = some (.agg [.int tb tag, .agg hfs]) → env₂[tv]? = some (.int tb tag))
    (hbody : ExecBody S I env cs.exitBU.body hs (.cont env₂ hs₂))
    (ht : stepTerm I env₂ hs₂ cs.exitBU.term = .halt o) (hinv : Inv G s base P b r fr env₂ cs.exit)
    (hbl : b.blocks[fr.block]? = some cs.blkN)
    (hst : fr.stmt = (carried cs.blkN cs.exitBU.term).length) (hq : Quiet rest) (hrel : StRel G s w hs₂) :
    ∃ e, (∃ m s' w', Steps P host I ⟨fr :: rest⟩ s w m s' w' ∧ StepExits P host I m s' w' e) ∧ OutMatches o e := by
  cases htg : cs.termTag? with
  | some p =>
    rcases p with ⟨tv, ty, u⟩
    exact (chain_termTag_noHalt htok hnoA htg (htag tv ty u htg) hinv ht).elim
  | none =>
    unfold chainTermOk at htok; simp only [hnoA, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, htg] at htok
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
    · let bs' : BlockSh := { cs.exitBlockSh with segs := (carried cs.blkN cs.exitBU.term).map (·, []) }
      have hseg : bs'.segs.map (·.1) = carried cs.blkN cs.exitBU.term := by
        simp [bs', Function.comp_def]
      have hst' : fr.stmt = bs'.segs.length := by simpa [bs'] using hst
      rcases Bool.or_eq_true_iff.mp htok with hh | hh
      · have hh' : haltOk P r bs' = true := hh
        obtain ⟨e, hx, hm⟩ := haltOk_sound (rest := rest) (w := w) hh' ht hinv hbl hseg hst'
        exact ⟨e, ⟨_, s, w, .refl _ _ _, hx⟩, hm⟩
      · have hh' : stopOk P r bs' = true := hh
        exact stopOk_sound hh' ht hinv hbl hseg hst' hq hrel

theorem chain_term_haltB {P : Program} {host : Fe.Host.Host Env World} {S : HSection} {I : ExecutionEnv} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {blks : List ChainSh} {cs : ChainSh}
    {env env₂ : HEnv} {hs hs₂ : Fe.Sonatina.H.State} {o : Fe.Sonatina.H.Outcome} {rest : List Frame} {w : World}
    (htok : chainTermOk P b S.module r blks cs = true) (hnoA : cs.assertMsgAlloc? = none)
    (htag : ∀ tv ty u, cs.termTag? = some (tv, ty, u) →
      ∀ tb tag hfs, env₂[u]? = some (.agg [.int tb tag, .agg hfs]) → env₂[tv]? = some (.int tb tag))
    (hbody : ExecBody S I env cs.exitBU.body hs (.cont env₂ hs₂))
    (ht : stepTerm I env₂ hs₂ cs.exitBU.term = .halt o) (hinv : Inv G s base P b r fr env₂ cs.exit)
    (hbl : b.blocks[fr.block]? = some cs.blkN)
    (hst : fr.stmt = (carried cs.blkN cs.exitBU.term).length) (hq : QuietB rest) (hrel : StRel G s w hs₂) :
    ∃ e, (∃ m s' w', Steps P host I ⟨fr :: rest⟩ s w m s' w' ∧ StepExits P host I m s' w' e) ∧ OutMatches o e := by
  cases htg : cs.termTag? with
  | some p =>
    rcases p with ⟨tv, ty, u⟩
    exact (chain_termTag_noHalt htok hnoA htg (htag tv ty u htg) hinv ht).elim
  | none =>
    unfold chainTermOk at htok; simp only [hnoA, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, htg] at htok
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
    · let bs' : BlockSh := { cs.exitBlockSh with segs := (carried cs.blkN cs.exitBU.term).map (·, []) }
      have hseg : bs'.segs.map (·.1) = carried cs.blkN cs.exitBU.term := by
        simp [bs', Function.comp_def]
      have hst' : fr.stmt = bs'.segs.length := by simpa [bs'] using hst
      rcases Bool.or_eq_true_iff.mp htok with hh | hh
      · have hh' : haltOk P r bs' = true := hh
        obtain ⟨e, hx, hm⟩ := haltOk_sound (rest := rest) (w := w) hh' ht hinv hbl hseg hst'
        exact ⟨e, ⟨_, s, w, .refl _ _ _, hx⟩, hm⟩
      · have hh' : stopOk P r bs' = true := hh
        exact stopOk_soundB hh' ht hinv hbl hseg hst' hq hrel

/-- Runtime invariant passed from `u_j` into `u_{j+1}[0]` for `divRem` (`div .wrapping` / `rem`). -/
structure HeadDiv where
  u : Nat
  st : Statement
  op : BinOp
  bop : Fe.Sonatina.BinOp
  bits : Nat
  sg : Bool
  x : ValueId
  y : ValueId
  ox : Fe.Sonatina.Operand
  oy : Fe.Sonatina.Operand
  v : Nat
  z : Nat
  zt : Fe.Sonatina.Ty
  fz : Nat
  preExit : Abs
  postExit : Abs
  n : Int
  m : Int
  p : Nat
  q : Nat

def HeadDiv.inst (hd : HeadDiv) : HStmt :=
  ⟨[(hd.z, hd.zt)], .base (.bin hd.bop hd.ox hd.oy)⟩

def HeadDiv.Valid (P : Program) (b : Body) (r : FnRec) (fr : Frame) (env : HEnv) (hd : HeadDiv) : Prop :=
  (∃ sid xOp yOp, hd.st = ⟨sid, .define hd.v (.binary hd.op xOp yOp)⟩ ∧ xOp.value = hd.x ∧ yOp.value = hd.y) ∧
  ∃ info, b.values[hd.x]? = some info ∧ intTy? P info.ty = some ⟨hd.bits, hd.sg⟩ ∧ 1 < hd.bits ∧
    divBinIs hd.op hd.sg hd.bop = true ∧
    fr.env[hd.x]? = some (some (.int hd.n)) ∧ fr.env[hd.y]? = some (some (.int hd.m)) ∧
    (Sem.IntTy.mk hd.bits hd.sg).fits hd.n = true ∧ (Sem.IntTy.mk hd.bits hd.sg).fits hd.m = true ∧
    evalOp env hd.ox = some (.int hd.bits hd.p) ∧ evalOp env hd.oy = some (.int hd.bits hd.q) ∧
    hd.q ≠ 0 ∧ hd.p = (Sem.IntTy.mk hd.bits hd.sg).pattern hd.n ∧
    hd.q = (Sem.IntTy.mk hd.bits hd.sg).pattern hd.m ∧
    hd.v < b.values.size ∧ hd.fz ∉ hd.preExit.dU ∧ hd.z ∉ hd.preExit.dU ∧ hd.z ≠ hd.fz ∧
    r.val hd.v = some (.var hd.z) ∧
    hd.postExit = { hd.preExit with dN := (hd.v, .word hd.bits hd.sg) :: hd.preExit.dN, dU := hd.z :: hd.fz :: hd.preExit.dU }

/-- Runtime invariant passed from `u_j` into side block `uMid` for `divChecked`. -/
structure DivMid where
  midU : Nat
  bMid : HBlock
  st : Statement
  bits : Nat
  sg : Bool
  x : ValueId
  y : ValueId
  ox : Fe.Sonatina.Operand
  oy : Fe.Sonatina.Operand
  v : Nat
  z : Nat
  zt : Fe.Sonatina.Ty
  ovf : Nat
  ovft : Fe.Sonatina.Ty
  fz : Nat
  panicOvfU : Nat
  nextU : Nat
  preExit : Abs
  postExit : Abs
  n : Int
  m : Int
  p : Nat
  q : Nat

def DivMid.Valid (P : Program) (b : Body) (r : FnRec) (fr : Frame) (env : HEnv) (dm : DivMid) : Prop :=
  (∃ sid xOp yOp, dm.st = ⟨sid, .define dm.v (.binary (.div .checked) xOp yOp)⟩ ∧
    xOp.value = dm.x ∧ yOp.value = dm.y) ∧
  ∃ info, b.values[dm.x]? = some info ∧ intTy? P info.ty = some ⟨dm.bits, dm.sg⟩ ∧ 1 < dm.bits ∧
    fr.env[dm.x]? = some (some (.int dm.n)) ∧ fr.env[dm.y]? = some (some (.int dm.m)) ∧
    (Sem.IntTy.mk dm.bits dm.sg).fits dm.n = true ∧ (Sem.IntTy.mk dm.bits dm.sg).fits dm.m = true ∧
    evalOp env dm.ox = some (.int dm.bits dm.p) ∧ evalOp env dm.oy = some (.int dm.bits dm.q) ∧
    dm.q ≠ 0 ∧ dm.p = (Sem.IntTy.mk dm.bits dm.sg).pattern dm.n ∧
    dm.q = (Sem.IntTy.mk dm.bits dm.sg).pattern dm.m ∧
    dm.v < b.values.size ∧ dm.fz ∉ dm.preExit.dU ∧ dm.z ∉ dm.preExit.dU ∧ dm.ovf ∉ dm.preExit.dU ∧
    dm.z ≠ dm.fz ∧ dm.ovf ≠ dm.z ∧ dm.ovf ≠ dm.fz ∧ r.val dm.v = some (.var dm.z) ∧
    dm.bMid.phis = [] ∧
    dm.bMid.body = [⟨[(dm.z, dm.zt), (dm.ovf, dm.ovft)],
      .divOvf (if dm.sg then .sdivo else .udivo) dm.ox dm.oy⟩] ∧
    dm.bMid.term = .base (.br (.var dm.ovf) dm.panicOvfU dm.nextU) ∧
    r.helpers.lookup dm.panicOvfU = some (.panic 0x11) ∧
    dm.postExit = { dm.preExit with
      dN := (dm.v, .word dm.bits dm.sg) :: dm.preExit.dN
      dU := dm.z :: dm.ovf :: dm.fz :: dm.preExit.dU }

/-- What a split stage's tail instruction and `br` terminator achieve at `stepTerm`. -/
def SplitTarget (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (base : Nat) (b : Body)
    (r : FnRec) (rest : List Frame) (G : W) (s : InterpState) (w : World) (fr : Frame) (env : HEnv)
    (stg : SplitStage) (dest : Nat) : Prop :=
  (∃ hk, r.helpers.lookup dest = some hk ∧ HelperExit P host I ⟨fr :: rest⟩ s w hk) ∨
  match stg.kind with
  | .checkedArith .. | .checkIndex .. =>
    dest = stg.nextU ∧ ∃ fr', Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧
      fr'.block = fr.block ∧ fr'.stmt = fr.stmt + 1 ∧ Inv G s base P b r fr' env stg.postExit
  | .divRem .. =>
    ∃ hd : HeadDiv, dest = stg.nextU ∧ hd.u = stg.nextU ∧ hd.st = stg.splitStmt ∧
      hd.preExit = stg.preExit ∧ hd.postExit = stg.postExit ∧ stg.nextHeadInst? = some hd.inst ∧
      Inv G s base P b r fr env stg.preExit ∧ hd.Valid P b r fr env
  | .divChecked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ midU _ bMid =>
    ∃ dm : DivMid, dest = dm.midU ∧ dm.midU = midU ∧ dm.bMid = bMid ∧
      dm.nextU = stg.nextU ∧ dm.st = stg.splitStmt ∧
      dm.preExit = stg.preExit ∧ dm.postExit = stg.postExit ∧
      Inv G s base P b r fr env stg.preExit ∧ dm.Valid P b r fr env

/-- Soundness of the head division/remainder instruction at index `0` of `u_{j+1}` after the zero check passed. -/
theorem headDiv_step {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {blk : Block}
    {hd : HeadDiv} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hinv : Inv G s base P b r fr env hd.preExit) (hval : hd.Valid P b r fr env)
    (hat : AtStmt fr blk hd.st) (hrel : StRel G s w hs) (hrun : InstRun S I env hs hd.inst o) :
    Sim P host I base b r rest G s w fr hd.postExit 1 o := by
  obtain ⟨⟨sid, xOp, yOp, hst, hxEq, hyEq⟩, info, hinfo, hty, hb, hbin, hfx, hfy, hn, hm, hex, hey, hq0, hpEq, hqEq,
    hv, hfz, hz, hne, hrv, hpost⟩ := hval
  rw [hst] at hat
  rw [← hxEq] at hfx hinfo
  rw [← hyEq] at hfy
  have hq0' : (Sem.IntTy.mk hd.bits hd.sg).pattern hd.m ≠ 0 := hqEq ▸ hq0
  obtain ⟨z, har, _, hrelZ⟩ := divBinIs_rel (W := G) (s := s) hbin hb hn hm hq0'
  have hstep : stepInst S.ctx I env hs (.base (.bin hd.bop hd.ox hd.oy)) =
      .ok [.int hd.bits (hd.bop.eval hd.bits ((Sem.IntTy.mk hd.bits hd.sg).pattern hd.n)
        ((Sem.IntTy.mk hd.bits hd.sg).pattern hd.m))] hs := by
    rw [← hpEq, ← hqEq]
    simp [stepInst, hex, hey, divBinIs_generic hbin, Fe.Sonatina.H.binVal, Fe.Sonatina.H.Val.isScalar,
      Fe.Sonatina.H.Val.bits]
  have hexpr : Fold.exprP P b (Fold.valP fr) (.binary hd.op xOp yOp) = some (.int z) := by
    cases hop : hd.op with
    | div ov =>
      cases ov with
      | wrapping =>
        rw [hop] at har
        simp [Fold.exprP, hinfo, Fold.valP, hfx, hfy, Fold.binaryP, hty, har, Fold.opP]
      | _ => simp [divBinIs, hop] at hbin
    | rem =>
      rw [hop] at har
      simp [Fold.exprP, hinfo, Fold.valP, hfx, hfy, Fold.binaryP, hty, har, Fold.opP]
    | _ => simp [divBinIs, hop] at hbin
  have hsteps : Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal hd.v (.int z)).succ :: rest⟩ s w :=
    .single (Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h) hexpr (hinv.envSize ▸ hv))
  rw [hpost]
  unfold HeadDiv.inst at hrun
  cases hrun with
  | step hi hbv =>
    rw [hstep] at hi; cases hi
    have henv := bindVals_one hbv
    subst henv
    refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl, ?_, hrel⟩
    refine Inv.setVal hinv (fun k hk => ?_) (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hv ?_ ?_
    · exact insert_ne (fun he => hz (he ▸ hk))
    · rw [hrv]
      simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
      exact hrelZ
    · intro k hk
      rw [hrv] at hk
      cases hk
      exact List.mem_cons_self
  | exit hi => rw [hstep] at hi; cases hi
  | ub hi => rw [hstep] at hi; cases hi
  | alloca hi => simp [HeadDiv.inst] at hi
  | objAlloc hi => simp [HeadDiv.inst] at hi
  | malloc hi => simp [HeadDiv.inst] at hi
  | exhausted hi => simp [HeadDiv.inst] at hi

/-- What `splitCheckedOk`, `splitDivRemOk`, or `splitDivCheckedOk` establishes at the end of `stg`. -/
def SplitStageOk (P : Program) (b : Body) (r : FnRec) (stg : SplitStage) : Prop :=
  match stg.kind with
  | .checkedArith .. => splitCheckedOk P b r stg.bU stg.nextU stg.preExit stg.splitStmt stg.tailInst =
      some (stg.kind, stg.postExit)
  | .divRem .. => ∃ i2, splitDivRemOk P b r stg.bU stg.nextU stg.preExit stg.splitStmt stg.tailInst i2 =
      some (stg.kind, stg.postExit)
  | .divChecked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ midU _ bMid =>
    splitDivCheckedOk P b r stg.bU midU bMid stg.nextU stg.preExit stg.splitStmt stg.tailInst =
      some (stg.kind, stg.postExit)
  | .checkIndex .. =>
    splitCheckIndexOk P r stg.bU stg.nextU stg.preExit stg.splitStmt stg.tailInst stg.tailInst2? =
      some (stg.kind, stg.postExit)

private theorem ite_some_eq {α : Type _} {P : Prop} [Decidable P] {x y : α}
    (h : (if P then some x else none) = some y) : P ∧ x = y := by
  by_cases hp : P <;> simp_all

theorem splitCheckedOk_spec {P : Program} {b : Body} {r : FnRec} {bU : HBlock} {uNext : Nat}
    {a : Abs} {st : Statement} {i : HStmt} {kind : SplitKind} {post : Abs}
    (h : splitCheckedOk P b r bU uNext a st i = some (kind, post)) :
    ∃ sid v op x y z zt ovf ovft oop ox oy info bits sg panicU,
      st = ⟨sid, .define v (.binary op x y)⟩ ∧
      i = ⟨[(z, zt), (ovf, ovft)], .base (.ovf oop ox oy)⟩ ∧
      b.values[x.value]? = some info ∧ intTy? P info.ty = some ⟨bits, sg⟩ ∧
      bU.term = .base (.br (.var ovf) panicU uNext) ∧
      1 < bits ∧ ovfOpIs op sg oop = true ∧
      a.cls x.value = some (.word bits sg) ∧ a.cls y.value = some (.word bits sg) ∧
      r.val x.value = some ox ∧ r.val y.value = some oy ∧
      v < b.values.size ∧ z ∉ a.dU ∧ ovf ∉ a.dU ∧ ovf ≠ z ∧ r.val v = some (.var z) ∧
      r.helpers.lookup panicU = some (.panic 0x11) ∧
      kind = .checkedArith op oop bits sg x.value y.value ox oy v z ovf zt ovft panicU ∧
      post = { a with dN := (v, .word bits sg) :: a.dN, dU := z :: ovf :: a.dU } := by
  rcases st with ⟨sid, sk⟩
  simp only [splitCheckedOk] at h
  cases sk with
  | define v e =>
    cases e with
    | binary op x y =>
      rcases i with ⟨dsts, hi⟩
      cases dsts with
      | nil => simp at h
      | cons p1 rest1 =>
        cases rest1 with
        | nil => simp at h
        | cons p2 rest2 =>
          cases rest2 with
          | cons _ _ => simp at h
          | nil =>
            cases hi with
            | base bi =>
              cases bi with
              | ovf oop ox oy =>
                rcases p1 with ⟨z, zt⟩; rcases p2 with ⟨ovf, ovft⟩
                simp only [Option.bind_eq_some_iff] at h
                obtain ⟨info, hinfo, ⟨bits, sg⟩, hty, h⟩ := h
                cases htm : bU.term with
                | base t =>
                  cases t with
                  | br cond panicU dNext =>
                    cases cond with
                    | var cv =>
                      simp only [htm] at h
                      obtain ⟨hc, heq⟩ := ite_some_eq h
                      obtain ⟨rfl, rfl⟩ := heq
                      obtain ⟨hb, hop, hcx, hcy, hvx, hvy, hv, -, hz, hovf, hne, hrv, hcv, hdN, hpan⟩ := hc
                      exact ⟨sid, v, op, x, y, z, zt, ovf, ovft, oop, ox, oy, info, bits, sg, panicU,
                        rfl, rfl, hinfo, hty, by rw [hcv, hdN], hb, hop, hcx, hcy, valIs_eq hvx, valIs_eq hvy,
                        hv, hz, hovf, hne, valIs_eq hrv, hpan, rfl, rfl⟩
                    | imm _ _ => simp [htm] at h
                  | _ => simp [htm] at h
                | _ => simp [htm] at h
              | _ => simp at h
            | _ => simp at h
    | _ => simp [splitCheckedOk] at h
  | _ => simp [splitCheckedOk] at h

theorem splitDivRemOk_spec {P : Program} {b : Body} {r : FnRec} {bU : HBlock} {uNext : Nat}
    {a : Abs} {st : Statement} {i1 i2 : HStmt} {kind : SplitKind} {post : Abs}
    (h : splitDivRemOk P b r bU uNext a st i1 i2 = some (kind, post)) :
    ∃ sid v op x y fz fzt a0 b0 z zt bop ox oy info bits sg panicU,
      st = ⟨sid, .define v (.binary op x y)⟩ ∧
      i1 = ⟨[(fz, fzt)], .base (.cmp .eq a0 b0)⟩ ∧
      i2 = ⟨[(z, zt)], .base (.bin bop ox oy)⟩ ∧
      b.values[x.value]? = some info ∧ intTy? P info.ty = some ⟨bits, sg⟩ ∧
      bU.term = .base (.br (.var fz) panicU uNext) ∧
      1 < bits ∧ divBinIs op sg bop = true ∧ eqZeroOperands bits oy a0 b0 = true ∧
      a.cls x.value = some (.word bits sg) ∧ a.cls y.value = some (.word bits sg) ∧
      r.val x.value = some ox ∧ r.val y.value = some oy ∧
      v < b.values.size ∧ fz ∉ a.dU ∧ z ∉ a.dU ∧ z ≠ fz ∧ r.val v = some (.var z) ∧
      r.helpers.lookup panicU = some (.panic 0x12) ∧
      kind = .divRem op bop bits sg x.value y.value ox oy v fz z fzt zt a0 b0 panicU ∧
      post = { a with dN := (v, .word bits sg) :: a.dN, dU := z :: fz :: a.dU } := by
  rcases st with ⟨sid, sk⟩
  simp only [splitDivRemOk] at h
  cases sk with
  | define v e =>
    cases e with
    | binary op x y =>
      rcases i1 with ⟨dsts1, hi1⟩
      rcases i2 with ⟨dsts2, hi2⟩
      cases dsts1 with
      | cons p1 rest1 =>
        cases rest1 with
        | nil =>
          cases dsts2 with
          | cons p2 rest2 =>
            cases rest2 with
            | nil =>
              cases hi1 with
              | base bi1 =>
                cases bi1 with
                | cmp cop a0 b0 =>
                  cases cop with
                  | eq =>
                    cases hi2 with
                    | base bi2 =>
                      cases bi2 with
                      | bin bop ox oy =>
                        rcases p1 with ⟨fz, fzt⟩; rcases p2 with ⟨z, zt⟩
                        simp only [Option.bind_eq_some_iff] at h
                        obtain ⟨info, hinfo, ⟨bits, sg⟩, hty, h⟩ := h
                        cases htm : bU.term with
                        | base t =>
                          cases t with
                          | br cond panicU dNext =>
                            cases cond with
                            | var cv =>
                              simp only [htm] at h
                              obtain ⟨hc, heq⟩ := ite_some_eq h
                              obtain ⟨rfl, rfl⟩ := heq
                              obtain ⟨hb, hdb, heqz, hcx, hcy, hvx, hvy, hv, -, hfz, hz, hne, hrv, hcv, hdN, hpan⟩ := hc
                              exact ⟨sid, v, op, x, y, fz, fzt, a0, b0, z, zt, bop, ox, oy, info, bits, sg, panicU,
                                rfl, rfl, rfl, hinfo, hty, by rw [hcv, hdN], hb, hdb, heqz, hcx, hcy, valIs_eq hvx, valIs_eq hvy,
                                hv, hfz, hz, hne, valIs_eq hrv, hpan, rfl, rfl⟩
                            | imm _ _ => simp [htm] at h
                          | _ => simp [htm] at h
                        | _ => simp [htm] at h
                      | _ => simp at h
                    | _ => simp at h
                  | _ => simp at h
                | _ => simp at h
              | _ => simp at h
            | cons _ _ => simp at h
          | nil => simp at h
        | cons _ _ => simp at h
      | nil => simp at h
    | _ => simp [splitDivRemOk] at h
  | _ => simp [splitDivRemOk] at h

theorem splitDivCheckedOk_spec {P : Program} {b : Body} {r : FnRec} {bU : HBlock} {uMid : Nat}
    {bMid : HBlock} {uNext : Nat} {a : Abs} {st : Statement} {i1 : HStmt} {kind : SplitKind} {post : Abs}
    (h : splitDivCheckedOk P b r bU uMid bMid uNext a st i1 = some (kind, post)) :
    ∃ sid v x y fz fzt a0 b0 z zt ovf ovft dop ox oy info bits sg panicZeroU panicOvfU,
      st = ⟨sid, .define v (.binary (.div .checked) x y)⟩ ∧
      i1 = ⟨[(fz, fzt)], .base (.cmp .eq a0 b0)⟩ ∧
      b.values[x.value]? = some info ∧ intTy? P info.ty = some ⟨bits, sg⟩ ∧
      bU.term = .base (.br (.var fz) panicZeroU uMid) ∧
      bMid.phis = [] ∧
      bMid.body = [⟨[(z, zt), (ovf, ovft)], .divOvf dop ox oy⟩] ∧
      bMid.term = .base (.br (.var ovf) panicOvfU uNext) ∧
      dop = (if sg then .sdivo else .udivo) ∧
      1 < bits ∧ eqZeroOperands bits oy a0 b0 = true ∧
      a.cls x.value = some (.word bits sg) ∧ a.cls y.value = some (.word bits sg) ∧
      r.val x.value = some ox ∧ r.val y.value = some oy ∧
      v < b.values.size ∧ fz ∉ a.dU ∧ z ∉ a.dU ∧ ovf ∉ a.dU ∧ z ≠ fz ∧ ovf ≠ z ∧ ovf ≠ fz ∧
      r.val v = some (.var z) ∧
      r.helpers.lookup panicZeroU = some (.panic 0x12) ∧
      r.helpers.lookup panicOvfU = some (.panic 0x11) ∧
      kind = .divChecked bits sg x.value y.value ox oy v fz z ovf fzt zt ovft a0 b0 panicZeroU uMid panicOvfU bMid ∧
      post = { a with dN := (v, .word bits sg) :: a.dN, dU := z :: ovf :: fz :: a.dU } := by
  rcases st with ⟨sid, sk⟩
  simp only [splitDivCheckedOk] at h
  cases sk with
  | define v e =>
    cases e with
    | binary op x y =>
      cases op with
      | div ov =>
        cases ov with
        | checked =>
          rcases i1 with ⟨dsts1, hi1⟩
          cases dsts1 with
          | cons p1 rest1 =>
            cases rest1 with
            | nil =>
              cases hi1 with
              | base bi1 =>
                cases bi1 with
                | cmp cop a0 b0 =>
                  cases cop with
                  | eq =>
                    rcases p1 with ⟨fz, fzt⟩
                    simp only [Option.bind_eq_some_iff] at h
                    obtain ⟨info, hinfo, ⟨bits, sg⟩, hty, h⟩ := h
                    cases htm : bU.term with
                    | base t1 =>
                      cases t1 with
                      | br cond1 panicZeroU dMid =>
                        cases cond1 with
                        | var cv1 =>
                          cases hbm : bMid.body with
                          | cons bi restM =>
                            cases restM with
                            | nil =>
                              rcases bi with ⟨dstsM, instM⟩
                              cases dstsM with
                              | cons pm1 restpm1 =>
                                cases restpm1 with
                                | cons pm2 restpm2 =>
                                  cases restpm2 with
                                  | nil =>
                                    cases instM with
                                    | divOvf dop ox oy =>
                                      cases hmt : bMid.term with
                                      | base t2 =>
                                        cases t2 with
                                        | br cond2 panicOvfU dNext =>
                                          cases cond2 with
                                          | var cv2 =>
                                            rcases pm1 with ⟨z, zt⟩; rcases pm2 with ⟨ovf, ovft⟩
                                            simp only [htm, hbm, hmt] at h
                                            obtain ⟨hc, heq⟩ := ite_some_eq h
                                            obtain ⟨rfl, rfl⟩ := heq
                                            obtain ⟨hb1, hmPhis, hdop, heqz, hcx, hcy, hvx, hvy, hv, -, hfz, hz, hovf,
                                              hnz, hno, hnof, hrv, hcv1, hdM, hcv2, hdN, hpan0, hpan1⟩ := hc
                                            exact ⟨sid, v, x, y, fz, fzt, a0, b0, z, zt, ovf, ovft, dop, ox, oy, info,
                                              bits, sg, panicZeroU, panicOvfU, rfl, rfl, hinfo, hty, by rw [hcv1, hdM],
                                              List.isEmpty_iff.mp hmPhis, rfl, by rw [hcv2, hdN], hdop, hb1, heqz, hcx, hcy,
                                              valIs_eq hvx, valIs_eq hvy, hv, hfz, hz, hovf, hnz, hno, hnof, valIs_eq hrv,
                                              hpan0, hpan1, rfl, rfl⟩
                                          | imm _ _ => simp [htm, hbm, hmt] at h
                                        | _ => simp [htm, hbm, hmt] at h
                                      | _ => simp [htm, hbm, hmt] at h
                                    | _ => simp [htm, hbm] at h
                                  | cons _ _ => simp [htm, hbm] at h
                                | nil => simp [htm, hbm] at h
                              | nil => simp [htm, hbm] at h
                            | cons _ _ => simp [htm, hbm] at h
                          | nil => simp [htm, hbm] at h
                        | imm _ _ => simp [htm] at h
                      | _ => simp [htm] at h
                    | _ => simp [htm] at h
                  | _ => simp at h
                | _ => simp at h
              | _ => simp at h
            | cons _ _ => simp at h
          | nil => simp at h
        | _ => simp [splitDivCheckedOk] at h
      | _ => simp [splitDivCheckedOk] at h
    | _ => simp [splitDivCheckedOk] at h
  | _ => simp [splitDivCheckedOk] at h

private theorem invAgree {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec}
    {fr : Frame} {env env' : HEnv} {a : Abs}
    (h : Inv G s base P b r fr env a) (hag : ∀ k ∈ a.dU, env'[k]? = env[k]?) :
    Inv G s base P b r fr env' a :=
  ⟨h.work, h.pending, h.borrows, h.sessions,
    fun v c hv => let ⟨y, hy, hr⟩ := h.vals v c hv
      ⟨y, hy, by rwa [bind_evalOp_agree (h.rho v c hv) hag]⟩,
    h.rho, h.roots.agree (fun j hj => hag j (h.varsIn j hj)), h.varsIn,
    h.body, h.flags, h.envSize, h.baseLe,
    fun k off len hw => let ⟨hk', hwr⟩ := h.written k off len hw
      ⟨hk', fun blk o he => hwr blk o (by rwa [← hag k hk'])⟩,
    h.spent, h.extIn, h.extSnaps,
    fun u k ht => let ⟨hu, tb, hs', he⟩ := h.tags u k ht; ⟨hu, tb, hs', by rwa [hag u hu]⟩⟩

private theorem inv_extend_dU {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec}
    {fr : Frame} {env env' : HEnv} {a : Abs} {extra : List Nat}
    (h : Inv G s base P b r fr env a) (hag : ∀ k ∈ a.dU, env'[k]? = env[k]?) :
    Inv G s base P b r fr env' { a with dU := extra ++ a.dU } :=
  ⟨h.work, h.pending, h.borrows, h.sessions,
    fun v c hv => let ⟨y, hy, hr⟩ := h.vals v c hv
      ⟨y, hy, by rwa [bind_evalOp_agree (h.rho v c hv) hag]⟩,
    fun v c hv k hk => List.mem_append_right extra (h.rho v c hv k hk),
    h.roots.agree (fun j hj => hag j (h.varsIn j hj)),
    fun j hj => List.mem_append_right extra (h.varsIn j hj),
    h.body, h.flags, h.envSize, h.baseLe,
    fun k off len hw => let ⟨hk', hwr⟩ := h.written k off len hw
      ⟨List.mem_append_right extra hk', fun blk o he => hwr blk o (by rwa [← hag k hk'])⟩,
    h.spent, h.extIn, h.extSnaps,
    fun u k ht => let ⟨hu, tb, hs', he⟩ := h.tags u k ht
      ⟨List.mem_append_right extra hu, tb, hs', by rwa [hag u hu]⟩⟩

theorem stepTo_checkIndex {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {fr : Frame} {blk : Block}
    {id : Nat} {index : Index} {array : TypeId} {tinfo : TypeInfo} {elem : TypeId} {len n : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨id, .checkIndex index array⟩) (hinfo : P.types[array]? = some tinfo)
    (hk : tinfo.kind = .array elem len) (hn : (indexNat fr index : InterpM Env World Nat) = pure n)
    (hlt : n < len) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  unfold StepTo
  rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, hn, pure_bind, typeInfo, hinfo, expectSome_some, hk, hlt,
    ↓reduceIte, next_eq hat.flags hat.block hat.stmt]
  rfl

theorem stepExits_checkIndex_panic {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {fr : Frame}
    {blk : Block} {id : Nat} {index : Index} {array : TypeId} {tinfo : TypeInfo} {elem : TypeId} {len n : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨id, .checkIndex index array⟩) (hinfo : P.types[array]? = some tinfo)
    (hk : tinfo.kind = .array elem len) (hn : (indexNat fr index : InterpM Env World Nat) = pure n)
    (hge : ¬ n < len) :
    StepExits P host I ⟨fr :: rest⟩ s w (.panic 0x32) := by
  unfold StepExits
  rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, hn, pure_bind, typeInfo, hinfo, expectSome_some, hk, hge,
    ↓reduceIte, go_map, go_liftHost, Fe.M.exec_bind, Fe.M.exec_panic]

theorem checkIndexOperands_eval {env : HEnv} {cop : Fe.Sonatina.CmpOp} {lhs rhs idxOp : Fe.Sonatina.Operand}
    {isLt : Bool} {bits len n : Nat}
    (hco : checkIndexOperands? cop lhs rhs = some (isLt, bits, len, idxOp))
    (hev : evalOp env idxOp = some (.int bits n)) :
    ∃ pa pb, evalOp env lhs = some (.int bits pa) ∧ evalOp env rhs = some (.int bits pb) ∧
      cop.eval bits pa pb = (if isLt then decide (n < len) else !decide (n < len)) := by
  unfold checkIndexOperands? at hco
  split at hco
  · cases hco; exact ⟨n, _, hev, rfl, rfl⟩
  · cases hco; refine ⟨_, n, rfl, hev, ?_⟩; simp [Fe.Sonatina.CmpOp.eval, gt_iff_lt]
  · cases hco; refine ⟨n, _, hev, rfl, ?_⟩; rw [Bool.eq_iff_iff]; simp [Fe.Sonatina.CmpOp.eval]
  · cases hco; refine ⟨_, n, rfl, hev, ?_⟩; rw [Bool.eq_iff_iff]; simp [Fe.Sonatina.CmpOp.eval]
  · cases hco

theorem indexCheckOp_eval {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {a : Abs} {bits : Nat} {index : Index} {idxOp : Fe.Sonatina.Operand}
    (hop : indexCheckOp? r a bits index idxOp = true) (hinv : Inv G s base P b r fr env a) :
    ∃ n : Nat, (indexNat fr index : InterpM Env World Nat) = pure n ∧ evalOp env idxOp = some (.int bits n) := by
  cases index with
  | const k =>
    cases idxOp with
    | var _ => simp [indexCheckOp?] at hop
    | imm b' k' =>
      simp only [indexCheckOp?, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hop
      obtain ⟨⟨_, hb⟩, hk⟩ := hop
      subst hb hk
      exact ⟨_, rfl, rfl⟩
  | value idx =>
    simp only [indexCheckOp?, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hop
    obtain ⟨⟨hb, hcls⟩, hval⟩ := hop
    obtain ⟨x, hx, hrel⟩ := hinv.vals _ _ hcls
    rw [valIs_eq hval, Option.bind_some] at hrel
    rcases valRel_word_cases hrel with ⟨m, rfl, hev, -, hf⟩ | ⟨_, _, -, h1⟩
    · have hf' : 0 ≤ m ∧ m < (2 ^ bits : Int) := by
        simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true_eq] at hf
        omega
      have hpat : (Sem.IntTy.mk bits false).pattern m = m.toNat := by
        simp only [Sem.IntTy.pattern]
        rw [Int.emod_eq_of_lt hf'.1 (by exact_mod_cast hf'.2)]
      refine ⟨m.toNat, ?_, ?_⟩
      · simp [indexNat, Fold.value_eq hx, hf'.1]
      · simpa [hpat] using hev
    · omega

theorem splitCheckIndexOk_spec {P : Program} {r : FnRec} {bU : HBlock} {uNext : Nat} {a : Abs}
    {st : Statement} {i1 : HStmt} {i2? : Option HStmt} {kind : SplitKind} {post : Abs}
    (h : splitCheckIndexOk P r bU uNext a st i1 i2? = some (kind, post)) :
    ∃ sid index array tinfo elem len isLt bits cop lhs rhs idxOp z1 z1t z2? panicU panicOnTrue,
      st = ⟨sid, .checkIndex index array⟩ ∧
      i1 = ⟨[(z1, z1t)], .base (.cmp cop lhs rhs)⟩ ∧
      P.types[array]? = some tinfo ∧ tinfo.kind = .array elem len ∧
      checkIndexOperands? cop lhs rhs = some (isLt, bits, len, idxOp) ∧
      indexCheckOp? r a bits index idxOp = true ∧
      z1 ∉ a.dU ∧
      r.helpers.lookup panicU = some (.panic 0x32) ∧
      bU.term = .base (.br (.var (match z2? with | none => z1 | some (z2, _) => z2))
        (if panicOnTrue then panicU else uNext) (if panicOnTrue then uNext else panicU)) ∧
      (match z2? with
       | none => i2? = none ∧ panicOnTrue = !isLt ∧ post = { a with dU := z1 :: a.dU }
       | some (z2, z2t) => i2? = some ⟨[(z2, z2t)], .base (.isZero (.var z1))⟩ ∧
         z2 ∉ a.dU ∧ z2 ≠ z1 ∧ panicOnTrue = isLt ∧
         post = { a with dU := z2 :: z1 :: a.dU }) ∧
      kind = .checkIndex bits len index array cop lhs rhs z1 z1t z2? panicU panicOnTrue := by
  rcases st with ⟨sid, sk⟩
  rcases i1 with ⟨dsts, hi1⟩
  cases sk with
  | checkIndex index array =>
    rcases dsts with _ | ⟨⟨z1, z1t⟩, _ | _⟩
    · simp [splitCheckIndexOk] at h
    · cases hi1 with
      | base bi1 =>
        cases bi1 with
        | cmp cop lhs rhs =>
          simp only [splitCheckIndexOk, Option.bind_eq_some_iff] at h
          obtain ⟨tinfo, hinfo, h⟩ := h
          cases htk : tinfo.kind with
          | array elem arrLen =>
            cases hco : checkIndexOperands? cop lhs rhs with
            | none => simp [htk, hco] at h
            | some res =>
              rcases res with ⟨isLt, bits, len, idxOp⟩
              cases htm : bU.term with
              | base bt =>
                cases bt with
                | br cond tDest eDest =>
                  cases cond with
                  | var cv =>
                    cases i2? with
                    | none =>
                      cases isLt
                      · simp only [htk, hco, htm] at h
                        obtain ⟨⟨hlen, hop, hz1, hcv, hd, hpan⟩, hpair⟩ := ite_some_eq h
                        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hd hpan hpair
                        obtain ⟨rfl, rfl⟩ := hpair
                        exact ⟨sid, index, array, tinfo, elem, arrLen, false, bits, cop, lhs, rhs, idxOp,
                          z1, z1t, none, tDest, true, rfl, rfl, hinfo, htk, hlen ▸ hco, hop, hz1, hpan,
                          by simp [hcv, hd], ⟨rfl, rfl, rfl⟩, hlen ▸ rfl⟩
                      · simp only [htk, hco, htm] at h
                        obtain ⟨⟨hlen, hop, hz1, hcv, hd, hpan⟩, hpair⟩ := ite_some_eq h
                        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hd hpan hpair
                        obtain ⟨rfl, rfl⟩ := hpair
                        exact ⟨sid, index, array, tinfo, elem, arrLen, true, bits, cop, lhs, rhs, idxOp,
                          z1, z1t, none, eDest, false, rfl, rfl, hinfo, htk, hlen ▸ hco, hop, hz1, hpan,
                          by simp [hcv, hd], ⟨rfl, rfl, rfl⟩, hlen ▸ rfl⟩
                    | some i2 =>
                      rcases i2 with ⟨dst2, hi2⟩
                      rcases dst2 with _ | ⟨⟨z2, z2t⟩, _ | _⟩
                      · simp [htk, hco, htm] at h
                      · cases hi2 with
                        | base bi2 =>
                          cases bi2 with
                          | isZero arg =>
                            cases arg with
                            | var z1' =>
                              cases isLt
                              · simp only [htk, hco, htm] at h
                                obtain ⟨⟨hlen, hop, hz1, hz2, hne, hz1', hcv, hd, hpan⟩, hpair⟩ := ite_some_eq h
                                simp only [Bool.false_eq_true, ↓reduceIte] at hd hpan hpair
                                obtain ⟨rfl, rfl⟩ := hpair
                                exact ⟨sid, index, array, tinfo, elem, arrLen, false, bits, cop, lhs, rhs, idxOp,
                                  z1, z1t, some (z2, z2t), eDest, false, rfl, rfl, hinfo, htk, hlen ▸ hco, hop, hz1,
                                  hpan, by simp [hcv, hd], ⟨by simp [hz1'], hz2, hne, rfl, rfl⟩, hlen ▸ rfl⟩
                              · simp only [htk, hco, htm] at h
                                obtain ⟨⟨hlen, hop, hz1, hz2, hne, hz1', hcv, hd, hpan⟩, hpair⟩ := ite_some_eq h
                                simp only [↓reduceIte] at hd hpan hpair
                                obtain ⟨rfl, rfl⟩ := hpair
                                exact ⟨sid, index, array, tinfo, elem, arrLen, true, bits, cop, lhs, rhs, idxOp,
                                  z1, z1t, some (z2, z2t), tDest, true, rfl, rfl, hinfo, htk, hlen ▸ hco, hop, hz1,
                                  hpan, by simp [hcv, hd], ⟨by simp [hz1'], hz2, hne, rfl, rfl⟩, hlen ▸ rfl⟩
                            | imm _ _ => simp [htk, hco, htm] at h
                          | _ => simp [htk, hco, htm] at h
                        | _ => simp [htk, hco, htm] at h
                      · simp [htk, hco, htm] at h
                  | imm _ _ => simp [htk, hco, htm] at h
                | _ => simp [htk, hco, htm] at h
              | _ => simp [htk, hco, htm] at h
          | _ => simp [htk] at h
        | _ => simp [splitCheckIndexOk] at h
      | _ => simp [splitCheckIndexOk] at h
    · simp [splitCheckIndexOk] at h
  | _ => simp [splitCheckIndexOk] at h

/-- Runtime invariant passed from `i1` (`z1 = cmp ...`) to `i2` (`z2 = is_zero z1`) of a 2-instruction `checkIndex`
    split stage. -/
structure HeadSplit2 where
  stg : SplitStage
  index : Index
  array : TypeId
  elem : TypeId
  len : Nat
  n : Nat
  z1 : Nat
  z2 : Nat
  z2t : Fe.Sonatina.Ty
  panicU : Nat
  panicOnTrue : Bool
  isLt : Bool

def HeadSplit2.inst (sp2 : HeadSplit2) : HStmt :=
  ⟨[(sp2.z2, sp2.z2t)], .base (.isZero (.var sp2.z1))⟩

def HeadSplit2.Valid (P : Program) (_b : Body) (r : FnRec) (fr : Frame) (env : HEnv) (sp2 : HeadSplit2) : Prop :=
  (∃ sid, sp2.stg.splitStmt = ⟨sid, .checkIndex sp2.index sp2.array⟩) ∧
  (∃ bits len' cop lhs rhs z1t z2',
    sp2.stg.kind = .checkIndex bits len' sp2.index sp2.array cop lhs rhs sp2.z1 z1t (some (sp2.z2, z2'))
      sp2.panicU sp2.panicOnTrue) ∧
  ∃ tinfo, P.types[sp2.array]? = some tinfo ∧ tinfo.kind = .array sp2.elem sp2.len ∧
    (indexNat fr sp2.index : InterpM Env World Nat) = pure sp2.n ∧
    sp2.z1 ∉ sp2.stg.preExit.dU ∧ sp2.z2 ∉ sp2.stg.preExit.dU ∧ sp2.z2 ≠ sp2.z1 ∧
    sp2.stg.bU.term = .base (.br (.var sp2.z2)
      (if sp2.panicOnTrue then sp2.panicU else sp2.stg.nextU)
      (if sp2.panicOnTrue then sp2.stg.nextU else sp2.panicU)) ∧
    r.helpers.lookup sp2.panicU = some (.panic 0x32) ∧
    sp2.stg.postExit = { sp2.stg.preExit with dU := sp2.z2 :: sp2.z1 :: sp2.stg.preExit.dU } ∧
    sp2.panicOnTrue = (sp2.isLt == true) ∧
    evalOp env (.var sp2.z1) =
      some (.int 1 (if (if sp2.isLt then decide (sp2.n < sp2.len) else !decide (sp2.n < sp2.len)) then 1 else 0))

theorem HeadSplit2.step {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {blk : Block}
    {sp2 : HeadSplit2} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hinv : Inv G s base P b r fr env sp2.stg.preExit) (hval : sp2.Valid P b r fr env)
    (hat : AtStmt fr blk sp2.stg.splitStmt) (hrel : StRel G s w hs) (hrun : InstRun S I env hs sp2.inst o) :
    (∀ out, o = .halt out → False) ∧
    (∀ env' hs', o = .cont env' hs' → StRel G s w hs' ∧ Inv G s base P b r fr env' sp2.stg.preExit ∧
      (∀ dest, stepTerm I env' hs' sp2.stg.bU.term = .goto dest →
        SplitTarget P host I base b r rest G s w fr env' sp2.stg dest) ∧
      (∀ vals, stepTerm I env' hs' sp2.stg.bU.term ≠ .ret vals) ∧
      (∀ out, stepTerm I env' hs' sp2.stg.bU.term ≠ .halt out)) := by
  obtain ⟨⟨sid, hst⟩, ⟨bits, len', cop, lhs, rhs, z1t, z2', hkind⟩,
    tinfo, hinfo, htk, hn, hz1, hz2, hne, hterm, hpan, hpost, hpot, hev⟩ := hval
  rw [hst] at hat
  have hstep : stepInst S.ctx I env hs (.base (.isZero (.var sp2.z1))) =
      .ok [.int 1 (if !(if sp2.isLt then decide (sp2.n < sp2.len) else !decide (sp2.n < sp2.len)) then 1 else 0)] hs := by
    by_cases hlt : sp2.n < sp2.len <;> cases hlt' : sp2.isLt <;>
      simp [stepInst, hev, hlt, hlt', Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word]
  unfold HeadSplit2.inst at hrun
  cases hrun with
  | step hi hbv =>
    rw [hstep] at hi; cases hi
    have henv := bindVals_one hbv
    subst henv
    set cond := !(if sp2.isLt then decide (sp2.n < sp2.len) else !decide (sp2.n < sp2.len))
    set env' := env.insert sp2.z2 (.int 1 (if cond then 1 else 0))
    have henvZ2 : env'[sp2.z2]? = some (.int 1 (if cond then 1 else 0)) := Std.TreeMap.getElem?_insert_self
    have hagr : ∀ k, k ∈ sp2.stg.preExit.dU → env'[k]? = env[k]? := fun k hkU =>
      insert_ne (fun he => hz2 (he ▸ hkU))
    have hinv' : Inv G s base P b r fr env' sp2.stg.preExit := invAgree hinv hagr
    refine ⟨(fun _ h => by cases h), fun _ _ heq => ?_⟩
    cases heq
    refine ⟨hrel, hinv', fun dest hgt => ?_, ?_, ?_⟩
    · rw [hterm] at hgt
      simp only [stepTerm, evalOp, henvZ2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, ↓reduceIte] at hgt
      by_cases hlt : sp2.n < sp2.len
      · right
        rw [hkind]
        have hdest : dest = sp2.stg.nextU := by
          cases hlt' : sp2.isLt
          · simp [cond, hlt, hlt', hpot] at hgt; exact hgt.symm
          · simp [cond, hlt, hlt', hpot] at hgt; exact hgt.symm
        refine ⟨hdest, fr.succ, .single (stepTo_checkIndex hat hinfo htk hn hlt), rfl, rfl, ?_⟩
        rw [hpost]
        exact (inv_extend_dU hinv hagr (extra := [sp2.z2, sp2.z1])).succ
      · left
        have hdest : dest = sp2.panicU := by
          cases hlt' : sp2.isLt
          · simp [cond, hlt, hlt', hpot] at hgt; exact hgt.symm
          · simp [cond, hlt, hlt', hpot] at hgt; exact hgt.symm
        subst hdest
        exact ⟨.panic 0x32, hpan, stepExits_checkIndex_panic hat hinfo htk hn hlt⟩
    · intro vals heq; rw [hterm] at heq
      simp [stepTerm, evalOp, henvZ2, Fe.Sonatina.H.Val.isScalar] at heq
    · intro out heq; rw [hterm] at heq
      simp [stepTerm, evalOp, henvZ2, Fe.Sonatina.H.Val.isScalar] at heq
  | exit hi => rw [hstep] at hi; cases hi
  | ub hi => rw [hstep] at hi; cases hi
  | alloca hi => simp at hi
  | objAlloc hi => simp at hi
  | malloc hi => simp at hi
  | exhausted hi => simp at hi

theorem splitCheckIndex2_i1_cmp {P : Program} {b : Body} {r : FnRec} {stg : SplitStage} {i2 : HStmt}
    (_hok : SplitStageOk P b r stg) (hi2 : stg.tailInst2? = some i2) :
    ∃ z1 z1t cop lhs rhs, stg.tailInst = ⟨[(z1, z1t)], .base (.cmp cop lhs rhs)⟩ := by
  cases hk : stg.kind <;> simp [SplitStage.tailInst2?, hk] at hi2
  case checkIndex bits len index array cop lhs rhs z1 z1t z2? panicU panicOnTrue =>
    cases z2? with
    | none => simp at hi2
    | some p => exact ⟨z1, z1t, cop, lhs, rhs, by simp [SplitStage.tailInst, hk]⟩

theorem splitCheckIndex2_step1 {P : Program} {I : ExecutionEnv} {S : HSection} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env env' : HEnv} {hs hs' : Fe.Sonatina.H.State}
    {stg : SplitStage} {i2 : HStmt} {vals : List Fe.Sonatina.H.Val}
    (hok : SplitStageOk P b r stg) (hi2 : stg.tailInst2? = some i2) (hinv : Inv G s base P b r fr env stg.preExit)
    (hstep : stepInst S.ctx I env hs stg.tailInst.inst = .ok vals hs')
    (hbv : Fe.Sonatina.H.bindVals S.module.structs env stg.tailInst.dsts vals = some env') :
    hs' = hs ∧ ∃ sp2 : HeadSplit2, sp2.stg = stg ∧ sp2.inst = i2 ∧ sp2.Valid P b r fr env' ∧
      Inv G s base P b r fr env' stg.preExit := by
  cases hk : stg.kind <;> simp [SplitStage.tailInst2?, hk] at hi2
  case checkIndex bits len index array cop lhs rhs z1 z1t z2? panicU panicOnTrue =>
    cases z2? with
    | none => simp at hi2
    | some pz =>
      rcases pz with ⟨z2, z2t⟩
      simp only [Option.some.injEq] at hi2
      simp only [SplitStageOk, hk] at hok
      obtain ⟨sid, index', array', tinfo, elem, len', isLt, bits', cop', lhs', rhs', idxOp,
        z1', z1t', z2'?, panicU', panicOnTrue',
        hst, htiEq, hinfo, htk, hco, hop, hz1, hpan, hterm, hz2p, hkeq⟩ := splitCheckIndexOk_spec hok
      cases hkeq
      obtain ⟨_, hz2, hne, hpot, hpost⟩ := hz2p
      have htailEq : stg.tailInst = ⟨[(z1, z1t)], .base (.cmp cop lhs rhs)⟩ := by
        simp [SplitStage.tailInst, hk]
      obtain ⟨n, hn, hev⟩ := indexCheckOp_eval hop hinv
      obtain ⟨pa, pb, hea, heb, hcmp⟩ := checkIndexOperands_eval hco hev
      have hstInst := stepInst_cmp (ctx := S.ctx) (I := I) (st := hs) (cop := cop) hea heb
      rw [htailEq] at hstep hbv
      dsimp only at hstep hbv
      rw [hstInst] at hstep
      injection hstep with hvals hhs
      subst hhs hvals
      have henv := bindVals_one hbv
      subst henv
      have henvZ1 : (env.insert z1 (.int 1 (if cop.eval bits pa pb then 1 else 0)))[z1]? =
          some (.int 1 (if cop.eval bits pa pb then 1 else 0)) := Std.TreeMap.getElem?_insert_self
      have hagr : ∀ k, k ∈ stg.preExit.dU →
          (env.insert z1 (.int 1 (if cop.eval bits pa pb then 1 else 0)))[k]? = env[k]? := fun k hkU =>
        insert_ne (fun he => hz1 (he ▸ hkU))
      refine ⟨rfl, ⟨stg, index, array, elem, len, n, z1, z2, z2t, panicU, panicOnTrue, isLt⟩,
        rfl, by simpa [HeadSplit2.inst] using hi2, ?_, invAgree hinv hagr⟩
      refine ⟨⟨sid, hst⟩, ⟨bits, len, cop, lhs, rhs, z1t, z2t, hk⟩, tinfo, hinfo, htk, hn, hz1, hz2, hne,
        ?_, hpan, hpost, hpot, ?_⟩
      · simpa using hterm
      · simp [evalOp, hcmp]

/-- Soundness of the split instruction at the end of `stg.u`: no halt/ub, and `stepTerm` satisfies `SplitTarget`. -/
theorem splitTail_step {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {blk : Block}
    {stg : SplitStage} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : SplitStageOk P b r stg) (ht2 : stg.tailInst2? = none) (hinv : Inv G s base P b r fr env stg.preExit)
    (hat : AtStmt fr blk stg.splitStmt) (hrel : StRel G s w hs) (hrun : InstRun S I env hs stg.tailInst o) :
    (∀ out, o = .halt out → False) ∧
    (∀ env' hs', o = .cont env' hs' → StRel G s w hs' ∧ Inv G s base P b r fr env' stg.preExit ∧
      (∀ dest, stepTerm I env' hs' stg.bU.term = .goto dest →
        SplitTarget P host I base b r rest G s w fr env' stg dest) ∧
      (∀ vals, stepTerm I env' hs' stg.bU.term ≠ .ret vals) ∧
      (∀ out, stepTerm I env' hs' stg.bU.term ≠ .halt out)) := by
  cases hk : stg.kind with
  | checkedArith op oop bits sg x y ox oy v z ovf zt ovft panicU =>
    simp only [SplitStageOk, hk] at hok
    obtain ⟨sid, v', op', xOp, yOp, z', zt', ovf', ovft', oop', ox', oy', info, bits', sg', panicU',
      hst, _, hinfo, hty, hterm, hb, hop, hcx, hcy, hvx, hvy, hv, hz, hovf, hne, hrv, hpan, hkeq, hpost⟩ :=
      splitCheckedOk_spec hok
    cases hkeq
    have hti' : stg.tailInst = ⟨[(z, zt), (ovf, ovft)], .base (.ovf oop ox oy)⟩ := by
      simp [SplitStage.tailInst, hk]
    rw [hti'] at hrun
    obtain ⟨vx, hfx, hrx⟩ := hinv.vals _ _ hcx
    obtain ⟨vy, hfy, hry⟩ := hinv.vals _ _ hcy
    rw [hvx, Option.bind_some] at hrx
    rw [hvy, Option.bind_some] at hry
    rcases valRel_word_cases hrx with ⟨n, rfl, hex, -, hn⟩ | ⟨_, _, -, h1⟩
    · rcases valRel_word_cases hry with ⟨m, rfl, hey, -, hm⟩ | ⟨_, _, -, h1⟩
      · have hstep := stepInst_ovf (ctx := S.ctx) (I := I) (st := hs) (oop := oop) hex hey
        cases hrun with
        | step hi hbv =>
          refine ⟨(fun _ h => by cases h), fun env' hs' heq => ?_⟩
          obtain ⟨he1, he2⟩ := BOut.cont.inj heq
          rw [he1] at hbv
          rw [he2] at hi
          rw [hstep] at hi; cases hi
          have hnd : ([(z, zt), (ovf, ovft)].map (·.1)).Nodup := by simp [hne.symm]
          have henvZ : env'[z]? = some (.int bits (oop.eval bits ((Sem.IntTy.mk bits sg).pattern n)
              ((Sem.IntTy.mk bits sg).pattern m)).1) := bindVals_get_any hbv hnd (j := 0) rfl rfl
          have henvOvf : env'[ovf]? = some (.int 1 (if (oop.eval bits ((Sem.IntTy.mk bits sg).pattern n)
              ((Sem.IntTy.mk bits sg).pattern m)).2 then 1 else 0)) := bindVals_get_any hbv hnd (j := 1) rfl rfl
          have hagr : ∀ k, k ∈ stg.preExit.dU → env'[k]? = env[k]? := fun k hkU =>
            bindVals_agree hbv (fun hmem => by
              simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> contradiction)
          refine ⟨hrel, invAgree hinv hagr, fun dest hgt => ?_, ?_, ?_⟩
          · have hovRel := ovfOpIs_rel (W := G) (s := s) hop hb hn hm
            dsimp only at hovRel
            rw [hterm] at hgt
            simp only [stepTerm, evalOp, henvOvf, Fe.Sonatina.H.Val.isScalar,
              Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, ↓reduceIte] at hgt
            cases hovFlag : (oop.eval bits ((Sem.IntTy.mk bits sg).pattern n)
                ((Sem.IntTy.mk bits sg).pattern m)).2
            · simp only [hovFlag, Bool.false_eq_true, ↓reduceIte, TRes.goto.injEq] at hgt
              simp only [hovFlag, ↓reduceIte] at hovRel
              obtain ⟨zv, har, _, hrelZ⟩ := hovRel
              subst hgt
              right
              simp only [hk]
              have hexpr : Fold.exprP P b (Fold.valP fr) (.binary op xOp yOp) = some (.int zv) := by
                cases hop' : op with
                | add ov =>
                  cases ov with
                  | checked => rw [hop'] at har; simp [Fold.exprP, hinfo, Fold.valP, hfx, hfy, Fold.binaryP, hty, har, Fold.opP]
                  | wrapping => simp [ovfOpIs, hop'] at hop
                | sub ov =>
                  cases ov with
                  | checked => rw [hop'] at har; simp [Fold.exprP, hinfo, Fold.valP, hfx, hfy, Fold.binaryP, hty, har, Fold.opP]
                  | wrapping => simp [ovfOpIs, hop'] at hop
                | mul ov =>
                  cases ov with
                  | checked => rw [hop'] at har; simp [Fold.exprP, hinfo, Fold.valP, hfx, hfy, Fold.binaryP, hty, har, Fold.opP]
                  | wrapping => simp [ovfOpIs, hop'] at hop
                | _ => simp [ovfOpIs, hop'] at hop
              have hsteps : Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int zv)).succ :: rest⟩ s w :=
                .single (Fold.stepTo_exprP (hst ▸ hat) hinv.body (fun _ _ h => Fold.valP_some h)
                  hexpr (hinv.envSize ▸ hv))
              refine ⟨rfl, (fr.setVal v (.int zv)).succ, hsteps, rfl, rfl, ?_⟩
              rw [hpost]
              exact Inv.setVal hinv hagr (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hv
                (by rw [hrv]; simp [evalOp, henvZ, hrelZ])
                (fun k hkV => by rw [hrv] at hkV; cases hkV; exact List.mem_cons_self)
            · simp only [hovFlag, Bool.true_eq_false, ↓reduceIte, TRes.goto.injEq] at hgt
              simp only [hovFlag, Bool.true_eq_false, ↓reduceIte] at hovRel
              subst hgt
              left
              exact ⟨.panic 0x11, hpan, stepExits_binary_panic (hst ▸ hat) hinv.body hinfo hty hfx hfy hovRel⟩
          · intro vals heq; rw [hterm] at heq
            simp [stepTerm, evalOp, henvOvf, Fe.Sonatina.H.Val.isScalar] at heq
          · intro out heq; rw [hterm] at heq
            simp [stepTerm, evalOp, henvOvf, Fe.Sonatina.H.Val.isScalar] at heq
        | exit hi => rw [hstep] at hi; cases hi
        | ub hi => rw [hstep] at hi; cases hi
        | alloca hi => simp at hi
        | objAlloc hi => simp at hi
        | malloc hi => simp at hi
        | exhausted hi => simp at hi
      · omega
    · omega
  | divRem op bop bits sg x y ox oy v fz z fzt zt a0 b0 panicU =>
    simp only [SplitStageOk, hk] at hok
    obtain ⟨i2, hok⟩ := hok
    obtain ⟨sid, v', op', xOp, yOp, fz', fzt', a0', b0', z', zt', bop', ox', oy', info, bits', sg', panicU',
      hst, _, _, hinfo, hty, hterm, hb, hdb, heqz, hcx, hcy, hvx, hvy, hv, hfz, hz, hne, hrv, hpan, hkeq, hpost⟩ :=
      splitDivRemOk_spec hok
    cases hkeq
    have hti' : stg.tailInst = ⟨[(fz, fzt)], .base (.cmp .eq a0 b0)⟩ := by simp [SplitStage.tailInst, hk]
    rw [hti'] at hrun
    obtain ⟨vx, hfx, hrx⟩ := hinv.vals _ _ hcx
    obtain ⟨vy, hfy, hry⟩ := hinv.vals _ _ hcy
    rw [hvx, Option.bind_some] at hrx
    rw [hvy, Option.bind_some] at hry
    rcases valRel_word_cases hrx with ⟨n, rfl, hex, -, hn⟩ | ⟨_, _, -, h1⟩
    · rcases valRel_word_cases hry with ⟨m, rfl, hey, -, hm⟩ | ⟨_, _, -, h1⟩
      · obtain ⟨pa, pb, hea, heb, heqEval⟩ := eqZeroOperands_eval heqz hey
        have hstep := stepInst_cmp (ctx := S.ctx) (I := I) (st := hs) (cop := .eq) hea heb
        rw [heqEval] at hstep
        cases hrun with
        | step hi hbv =>
          rw [hstep] at hi; cases hi
          have henv := bindVals_one hbv
          subst henv
          have henvFz : (env.insert fz (.int 1 (if ((Sem.IntTy.mk bits sg).pattern m == 0) = true then 1 else 0)))[fz]? =
              some (.int 1 (if ((Sem.IntTy.mk bits sg).pattern m == 0) = true then 1 else 0)) :=
            Std.TreeMap.getElem?_insert_self
          have hagr : ∀ k, k ∈ stg.preExit.dU →
              (env.insert fz (.int 1 (if ((Sem.IntTy.mk bits sg).pattern m == 0) = true then 1 else 0)))[k]? = env[k]? :=
            fun k hkU => insert_ne (fun he => hfz (he ▸ hkU))
          have hinv' : Inv G s base P b r fr
              (env.insert fz (.int 1 (if ((Sem.IntTy.mk bits sg).pattern m == 0) = true then 1 else 0))) stg.preExit :=
            invAgree hinv hagr
          have hex' : evalOp (env.insert fz (.int 1 (if ((Sem.IntTy.mk bits sg).pattern m == 0) = true then 1 else 0))) ox =
              some (.int bits ((Sem.IntTy.mk bits sg).pattern n)) := by
            have he := bind_evalOp_agree (hinv.rho _ _ hcx) hagr
            rw [hvx, Option.bind_some, Option.bind_some] at he
            exact he.trans hex
          have hey' : evalOp (env.insert fz (.int 1 (if ((Sem.IntTy.mk bits sg).pattern m == 0) = true then 1 else 0))) oy =
              some (.int bits ((Sem.IntTy.mk bits sg).pattern m)) := by
            have he := bind_evalOp_agree (hinv.rho _ _ hcy) hagr
            rw [hvy, Option.bind_some, Option.bind_some] at he
            exact he.trans hey
          refine ⟨(fun _ h => by cases h), fun _ _ heq => ?_⟩
          cases heq
          refine ⟨hrel, hinv', fun dest hgt => ?_, ?_, ?_⟩
          · rw [hterm] at hgt
            simp only [stepTerm, evalOp, henvFz, Fe.Sonatina.H.Val.isScalar,
              Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, ↓reduceIte] at hgt
            by_cases hq0 : (Sem.IntTy.mk bits sg).pattern m = 0
            · simp only [beq_iff_eq, hq0, ↓reduceIte, TRes.goto.injEq] at hgt
              subst hgt
              left
              refine ⟨.panic 0x12, hpan, ?_⟩
              have hm0 : m = 0 := (pattern_eq_zero_iff (by omega) hm).mp hq0
              have hfail : (Sem.IntTy.mk bits sg).arith op n m = .error (.panic 0x12) := by
                cases hop' : op with
                | div ov =>
                  cases ov with
                  | wrapping => simp [Sem.IntTy.arith, hm0]
                  | checked => simp [divBinIs, hop'] at hdb
                | rem => simp [Sem.IntTy.arith, hm0]
                | _ => simp [divBinIs, hop'] at hdb
              exact stepExits_binary_panic (hst ▸ hat) hinv.body hinfo hty hfx hfy hfail
            · have hbf : ((Sem.IntTy.mk bits sg).pattern m == 0) = false := beq_false_of_ne hq0
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, TRes.goto.injEq] at hgt
              subst hgt
              right
              simp only [hk]
              refine ⟨⟨stg.nextU, stg.splitStmt, op, bop, bits, sg, xOp.value, yOp.value, ox, oy, v, z, zt, fz,
                stg.preExit, stg.postExit, n, m, (Sem.IntTy.mk bits sg).pattern n, (Sem.IntTy.mk bits sg).pattern m⟩,
                rfl, rfl, rfl, rfl, rfl, by simp [SplitStage.nextHeadInst?, HeadDiv.inst, hk], hinv', ?_⟩
              exact ⟨⟨sid, xOp, yOp, hst, rfl, rfl⟩, info, hinfo, hty, hb, hdb, hfx, hfy, hn, hm,
                hex', hey', hq0, rfl, rfl, hv, hfz, hz, hne, hrv, hpost⟩
          · intro vals heq; rw [hterm] at heq
            simp [stepTerm, evalOp, henvFz, Fe.Sonatina.H.Val.isScalar] at heq
          · intro out heq; rw [hterm] at heq
            simp [stepTerm, evalOp, henvFz, Fe.Sonatina.H.Val.isScalar] at heq
        | exit hi => rw [hstep] at hi; cases hi
        | ub hi => rw [hstep] at hi; cases hi
        | alloca hi => simp at hi
        | objAlloc hi => simp at hi
        | malloc hi => simp at hi
        | exhausted hi => simp at hi
      · omega
    · omega
  | divChecked bits sg x y ox oy v fz z ovf fzt zt ovft a0 b0 panicZeroU midU panicOvfU bMid =>
    simp only [SplitStageOk, hk] at hok
    obtain ⟨sid, v', xOp, yOp, fz', fzt', a0', b0', z', zt', ovf', ovft', dop, ox', oy', info, bits', sg',
      panicZeroU', panicOvfU', hst, _, hinfo, hty, hterm, hmPhis, hbMid, hmTerm, hdop, hb, heqz, hcx, hcy,
      hvx, hvy, hv, hfz, hz, hovf, hnz, hno, hnof, hrv, hpan0, hpan1, hkeq, hpost⟩ :=
      splitDivCheckedOk_spec hok
    cases hkeq
    have hti' : stg.tailInst = ⟨[(fz, fzt)], .base (.cmp .eq a0 b0)⟩ := by simp [SplitStage.tailInst, hk]
    rw [hti'] at hrun
    obtain ⟨vx, hfx, hrx⟩ := hinv.vals _ _ hcx
    obtain ⟨vy, hfy, hry⟩ := hinv.vals _ _ hcy
    rw [hvx, Option.bind_some] at hrx
    rw [hvy, Option.bind_some] at hry
    rcases valRel_word_cases hrx with ⟨n, rfl, hex, -, hn⟩ | ⟨_, _, -, h1⟩
    · rcases valRel_word_cases hry with ⟨m, rfl, hey, -, hm⟩ | ⟨_, _, -, h1⟩
      · obtain ⟨pa, pb, hea, heb, heqEval⟩ := eqZeroOperands_eval heqz hey
        have hstep := stepInst_cmp (ctx := S.ctx) (I := I) (st := hs) (cop := .eq) hea heb
        rw [heqEval] at hstep
        cases hrun with
        | step hi hbv =>
          rw [hstep] at hi; cases hi
          have henv := bindVals_one hbv
          subst henv
          have henvFz : (env.insert fz (.int 1 (if ((Sem.IntTy.mk bits sg).pattern m == 0) = true then 1 else 0)))[fz]? =
              some (.int 1 (if ((Sem.IntTy.mk bits sg).pattern m == 0) = true then 1 else 0)) :=
            Std.TreeMap.getElem?_insert_self
          have hagr : ∀ k, k ∈ stg.preExit.dU →
              (env.insert fz (.int 1 (if ((Sem.IntTy.mk bits sg).pattern m == 0) = true then 1 else 0)))[k]? = env[k]? :=
            fun k hkU => insert_ne (fun he => hfz (he ▸ hkU))
          have hinv' : Inv G s base P b r fr
              (env.insert fz (.int 1 (if ((Sem.IntTy.mk bits sg).pattern m == 0) = true then 1 else 0))) stg.preExit :=
            invAgree hinv hagr
          have hex' : evalOp (env.insert fz (.int 1 (if ((Sem.IntTy.mk bits sg).pattern m == 0) = true then 1 else 0))) ox =
              some (.int bits ((Sem.IntTy.mk bits sg).pattern n)) := by
            have he := bind_evalOp_agree (hinv.rho _ _ hcx) hagr
            rw [hvx, Option.bind_some, Option.bind_some] at he
            exact he.trans hex
          have hey' : evalOp (env.insert fz (.int 1 (if ((Sem.IntTy.mk bits sg).pattern m == 0) = true then 1 else 0))) oy =
              some (.int bits ((Sem.IntTy.mk bits sg).pattern m)) := by
            have he := bind_evalOp_agree (hinv.rho _ _ hcy) hagr
            rw [hvy, Option.bind_some, Option.bind_some] at he
            exact he.trans hey
          refine ⟨(fun _ h => by cases h), fun _ _ heq => ?_⟩
          cases heq
          refine ⟨hrel, hinv', fun dest hgt => ?_, ?_, ?_⟩
          · rw [hterm] at hgt
            simp only [stepTerm, evalOp, henvFz, Fe.Sonatina.H.Val.isScalar,
              Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, ↓reduceIte] at hgt
            by_cases hq0 : (Sem.IntTy.mk bits sg).pattern m = 0
            · simp only [beq_iff_eq, hq0, ↓reduceIte, TRes.goto.injEq] at hgt
              subst hgt
              left
              refine ⟨.panic 0x12, hpan0, ?_⟩
              have hm0 : m = 0 := (pattern_eq_zero_iff (by omega) hm).mp hq0
              exact stepExits_binary_panic (hst ▸ hat) hinv.body hinfo hty hfx hfy (by simp [Sem.IntTy.arith, hm0])
            · have hbf : ((Sem.IntTy.mk bits sg).pattern m == 0) = false := beq_false_of_ne hq0
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, TRes.goto.injEq] at hgt
              subst hgt
              right
              simp only [hk]
              refine ⟨⟨midU, bMid, stg.splitStmt, bits, sg, xOp.value, yOp.value, ox, oy, v, z, zt, ovf, ovft,
                fz, panicOvfU, stg.nextU, stg.preExit, stg.postExit, n, m,
                (Sem.IntTy.mk bits sg).pattern n, (Sem.IntTy.mk bits sg).pattern m⟩,
                rfl, rfl, rfl, rfl, rfl, rfl, rfl, hinv', ?_⟩
              exact ⟨⟨sid, xOp, yOp, hst, rfl, rfl⟩, info, hinfo, hty, hb, hfx, hfy, hn, hm,
                hex', hey', hq0, rfl, rfl, hv, hfz, hz, hovf, hnz, hno, hnof, hrv,
                hmPhis, by rw [hbMid, hdop], hmTerm, hpan1, hpost⟩
          · intro vals heq; rw [hterm] at heq
            simp [stepTerm, evalOp, henvFz, Fe.Sonatina.H.Val.isScalar] at heq
          · intro out heq; rw [hterm] at heq
            simp [stepTerm, evalOp, henvFz, Fe.Sonatina.H.Val.isScalar] at heq
        | exit hi => rw [hstep] at hi; cases hi
        | ub hi => rw [hstep] at hi; cases hi
        | alloca hi => simp at hi
        | objAlloc hi => simp at hi
        | malloc hi => simp at hi
        | exhausted hi => simp at hi
      · omega
    · omega
  | checkIndex bits len index array cop lhs rhs z1 z1t z2? panicU panicOnTrue =>
    cases z2? with
    | some _ => simp [SplitStage.tailInst2?, hk] at ht2
    | none =>
      simp only [SplitStageOk, SplitStage.tailInst2?, hk] at hok
      obtain ⟨sid, index', array', tinfo, elem, len', isLt, bits', cop', lhs', rhs', idxOp,
        z1', z1t', z2'?, panicU', panicOnTrue',
        hst, _, hinfo, htk, hco, hop, hz1, hpan, hterm, hz2p, hkeq⟩ := splitCheckIndexOk_spec hok
      cases hkeq
      obtain ⟨-, hpot, hpost⟩ := hz2p
      rw [hst] at hat
      have hti' : stg.tailInst = ⟨[(z1, z1t)], .base (.cmp cop lhs rhs)⟩ := by
        simp [SplitStage.tailInst, hk]
      rw [hti'] at hrun
      obtain ⟨n, hn, hev⟩ := indexCheckOp_eval hop hinv
      obtain ⟨pa, pb, hea, heb, hcmp⟩ := checkIndexOperands_eval hco hev
      have hstep := stepInst_cmp (ctx := S.ctx) (I := I) (st := hs) (cop := cop) hea heb
      rw [hcmp] at hstep
      cases hrun with
      | step hi hbv =>
        rw [hstep] at hi; cases hi
        have henv := bindVals_one hbv
        subst henv
        set cond := if isLt then decide (n < len) else !decide (n < len)
        set env' := env.insert z1 (.int 1 (if cond then 1 else 0))
        have henvZ1 : env'[z1]? = some (.int 1 (if cond then 1 else 0)) := Std.TreeMap.getElem?_insert_self
        have hagr : ∀ k, k ∈ stg.preExit.dU → env'[k]? = env[k]? := fun k hkU =>
          insert_ne (fun he => hz1 (he ▸ hkU))
        have hinv' : Inv G s base P b r fr env' stg.preExit := invAgree hinv hagr
        refine ⟨(fun _ h => by cases h), fun _ _ heq => ?_⟩
        cases heq
        refine ⟨hrel, hinv', fun dest hgt => ?_, ?_, ?_⟩
        · simp only at hterm
          rw [hterm] at hgt
          simp only [stepTerm, evalOp, henvZ1, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
            Fe.Sonatina.H.Val.word, ↓reduceIte] at hgt
          by_cases hlt : n < len
          · right
            rw [hk]
            have hdest : dest = stg.nextU := by
              cases hlt' : isLt <;> simp [cond, hlt, hlt', hpot] at hgt <;> exact hgt.symm
            refine ⟨hdest, fr.succ, .single (stepTo_checkIndex hat hinfo htk hn hlt), rfl, rfl, ?_⟩
            rw [hpost]
            exact (inv_extend_dU hinv hagr (extra := [z1])).succ
          · left
            have hdest : dest = panicU := by
              cases hlt' : isLt <;> simp [cond, hlt, hlt', hpot] at hgt <;> exact hgt.symm
            subst hdest
            exact ⟨.panic 0x32, hpan, stepExits_checkIndex_panic hat hinfo htk hn hlt⟩
        · intro vals heq; simp only at hterm; rw [hterm] at heq
          simp [stepTerm, evalOp, henvZ1, Fe.Sonatina.H.Val.isScalar] at heq
        · intro out heq; simp only at hterm; rw [hterm] at heq
          simp [stepTerm, evalOp, henvZ1, Fe.Sonatina.H.Val.isScalar] at heq
      | exit hi => rw [hstep] at hi; cases hi
      | ub hi => rw [hstep] at hi; cases hi
      | alloca hi => simp at hi
      | objAlloc hi => simp at hi
      | malloc hi => simp at hi
      | exhausted hi => simp at hi

/-- Soundness of the side block `bMid` of a `divChecked` split: either panics with `0x11` or steps to `nextU`. -/
theorem divMid_step {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {blk : Block}
    {dm : DivMid} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {out : BOut}
    (hinv : Inv G s base P b r fr env dm.preExit) (hval : dm.Valid P b r fr env)
    (hat : AtStmt fr blk dm.st) (hrel : StRel G s w hs) (hbody : ExecBody S I env dm.bMid.body hs out) :
    (∀ o, out = .halt o → False) ∧
    (∀ env₂ hs₂, out = .cont env₂ hs₂ → StRel G s w hs₂ ∧
      (∀ dest, stepTerm I env₂ hs₂ dm.bMid.term = .goto dest →
        (dest = dm.panicOvfU ∧ HelperExit P host I ⟨fr :: rest⟩ s w (.panic 0x11)) ∨
        (dest = dm.nextU ∧ ∃ fr', Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧
          fr'.block = fr.block ∧ fr'.stmt = fr.stmt + 1 ∧ Inv G s base P b r fr' env₂ dm.postExit)) ∧
      (∀ vals, stepTerm I env₂ hs₂ dm.bMid.term ≠ .ret vals) ∧
      (∀ o, stepTerm I env₂ hs₂ dm.bMid.term ≠ .halt o)) := by
  obtain ⟨⟨sid, xOp, yOp, hst, hxEq, hyEq⟩, info, hinfo, hty, hb, hfx, hfy, hn, hm, hex, hey, hq0, hpEq, hqEq,
    hv, hfz, hz, hovf, hnz, hno, hnof, hrv, -, hbMid, hmTerm, _, hpost⟩ := hval
  rw [hst] at hat
  rw [← hxEq] at hfx hinfo
  rw [← hyEq] at hfy
  rw [hbMid] at hbody
  have hq0' : (Sem.IntTy.mk dm.bits dm.sg).pattern dm.m ≠ 0 := hqEq ▸ hq0
  have hstep := stepInst_divOvf (ctx := S.ctx) (I := I) (st := hs)
    (dop := if dm.sg then .sdivo else .udivo) hex hey
  rw [hpEq, hqEq] at hstep
  cases hbody with
  | step hi hbv hr =>
    cases hr
    refine ⟨(fun _ h => by cases h), fun env₂ hs₂ heq => ?_⟩
    obtain ⟨he1, he2⟩ := BOut.cont.inj heq
    rw [he1] at hbv
    rw [he2] at hi
    rw [hstep] at hi; cases hi
    have hnd : ([(dm.z, dm.zt), (dm.ovf, dm.ovft)].map (·.1)).Nodup := by simp [hno.symm]
    have henvZ : env₂[dm.z]? = some (.int dm.bits ((if dm.sg then Fe.Sonatina.H.DivOvfOp.sdivo else .udivo).eval
        dm.bits ((Sem.IntTy.mk dm.bits dm.sg).pattern dm.n) ((Sem.IntTy.mk dm.bits dm.sg).pattern dm.m)).1) :=
      bindVals_get_any hbv hnd (j := 0) rfl rfl
    have henvOvf : env₂[dm.ovf]? = some (.int 1 (if ((if dm.sg then Fe.Sonatina.H.DivOvfOp.sdivo else .udivo).eval
        dm.bits ((Sem.IntTy.mk dm.bits dm.sg).pattern dm.n) ((Sem.IntTy.mk dm.bits dm.sg).pattern dm.m)).2 then 1 else 0)) :=
      bindVals_get_any hbv hnd (j := 1) rfl rfl
    have hagr : ∀ k, k ∈ dm.preExit.dU → env₂[k]? = env[k]? := fun k hkU =>
      bindVals_agree hbv (fun hmem => by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> contradiction)
    refine ⟨hrel, fun dest hgt => ?_, ?_, ?_⟩
    · have hdivRel := divOvf_rel (W := G) (s := s) (sg := dm.sg) hb hn hm hq0'
      dsimp only at hdivRel
      rw [hmTerm] at hgt
      simp only [stepTerm, evalOp, henvOvf, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, ↓reduceIte] at hgt
      cases hovFlag : ((if dm.sg then Fe.Sonatina.H.DivOvfOp.sdivo else .udivo).eval dm.bits
          ((Sem.IntTy.mk dm.bits dm.sg).pattern dm.n) ((Sem.IntTy.mk dm.bits dm.sg).pattern dm.m)).2
      · simp only [hovFlag, Bool.false_eq_true, ↓reduceIte, TRes.goto.injEq] at hgt
        simp only [hovFlag, ↓reduceIte] at hdivRel
        obtain ⟨zv, har, _, hrelZ⟩ := hdivRel
        subst hgt
        right
        have hexpr : Fold.exprP P b (Fold.valP fr) (.binary (.div .checked) xOp yOp) = some (.int zv) := by
          simp [Fold.exprP, hinfo, Fold.valP, hfx, hfy, Fold.binaryP, hty, har, Fold.opP]
        have hsteps : Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal dm.v (.int zv)).succ :: rest⟩ s w :=
          .single (Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h) hexpr (hinv.envSize ▸ hv))
        refine ⟨rfl, (fr.setVal dm.v (.int zv)).succ, hsteps, rfl, rfl, ?_⟩
        rw [hpost]
        exact Inv.setVal hinv hagr
          (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) hv
          (by rw [hrv]; simp [evalOp, henvZ, hrelZ])
          (fun k hkV => by rw [hrv] at hkV; cases hkV; exact List.mem_cons_self)
      · simp only [hovFlag, Bool.true_eq_false, ↓reduceIte, TRes.goto.injEq] at hgt
        simp only [hovFlag, Bool.true_eq_false, ↓reduceIte] at hdivRel
        subst hgt
        left
        refine ⟨rfl, stepExits_binary_panic hat hinv.body hinfo hty hfx hfy hdivRel⟩
    · intro vals heq; rw [hmTerm] at heq
      simp [stepTerm, evalOp, henvOvf, Fe.Sonatina.H.Val.isScalar] at heq
    · intro o heq; rw [hmTerm] at heq
      simp [stepTerm, evalOp, henvOvf, Fe.Sonatina.H.Val.isScalar] at heq
  | exit hi => rw [hstep] at hi; cases hi
  | ub hi => rw [hstep] at hi; cases hi
  | alloca hi => simp at hi
  | objAlloc hi => simp at hi
  | malloc hi => simp at hi
  | exhausted hi => simp at hi
  | call hi => simp at hi
  | callHalt hi => simp at hi

end Fe.Link2
