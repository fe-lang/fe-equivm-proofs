import Fe.Sonatina.Link2.Templates

/-!
# C1: calls of bodies (`s4/link2/POC-PLAN.md` §3.4; tip T4c3)

`define v = call f(args)` of a body, with no effect argument, carried by one U instruction `call g ops`, where the
record `r'` of `g` (`recOf fns`, the records the checker reads with the caller's) lowers `f`:
- the call passes as many arguments as `f` takes, each an N value defined before it (`a.cls`);
- `r'`'s U parameters are as many as `ops`, and each carries a body argument (no effect argument): the argument the
  parameter names, of the parameter's class (the class the caller's state gives it), which U holds as the parameter's
  operand (`paramOk`); an argument U erases has no parameter;
- the result `v` is of `r'`'s return class (and its type's), held as nothing if `call g ops` defines nothing, or else as
  its one U value, bound fresh.

`callOk` checks it.  `call_sound` and `callHalt_sound` give `Sim` of the statement from what the callee's run gives
(`CalleeRet`, `CalleeHalt`): `funcSim_all` (`Link2/FuncSim.lean`) proves those by its induction on H's derivations, the
callee's run a part of the caller's, so recursion among the records needs no other argument.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HEnv HSection BOut stepInst bindVals evalOp IRes)

/-! ## The callee's record -/

/-- The plan table's record of the U function `g`. -/
def recOf (fns : List FnRec) (g : String) : Option FnRec := fns.find? (·.symbol == g)

theorem recOf_symbol {fns : List FnRec} {g : String} {r : FnRec} (h : recOf fns g = some r) : r.symbol = g := by
  have := List.find?_some h
  simpa using this

theorem recOf_mem {fns : List FnRec} {g : String} {r : FnRec} (h : recOf fns g = some r) : r ∈ fns :=
  List.mem_of_find?_eq_some h

/-! ## The check -/

/-- C1: the callee's U parameter `p` takes the U operand `o`: it carries a body argument of `args` (no effect argument),
    defined, of the parameter's class in the checker's state `a`, which U holds as `o`. -/
def paramOk (r : FnRec) (a : Abs) (args : Array Operand) (p : ParamRec) (o : Fe.Sonatina.Operand) : Bool :=
  match p.input with
  | .param i =>
    match args[i]? with
    | some arg => a.cls arg.value == some p.cls && valIs r arg.value (some o)
    | none => false
  | .effect _ => false

/-- C1: the statement `st`, a call of a body, against the U instructions `seg` that carry it, from the checker's state
    `a`: the state after it, if `seg` is one `call g ops` that carries it (see the header). -/
def callOk (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs) (st : Statement) :
    List HStmt → Option Abs
  | [⟨dsts, .base (.call g ops)⟩] =>
    match st.kind, recOf fns g with
    | .define v (.call _ f args effs), some r' =>
      if r'.func? = some f ∧ effs.isEmpty = true ∧ args.size = r'.arity ∧ ops.length = r'.params.length ∧
          args.all (fun o => (a.cls o.value).isSome) = true ∧
          (r'.params.zip ops).all (fun (p, o) => paramOk r a args p o) = true ∧
          v < b.values.size ∧ valClass P b v = some r'.ret then
        match dsts with
        | [] => if valIs r v none = true then some ⟨(v, r'.ret) :: a.dN, a.dU, a.slots⟩ else none
        | [(y, _)] =>
          if y ∉ a.dU ∧ valIs r v (some (.var y)) = true then some ⟨(v, r'.ret) :: a.dN, y :: a.dU, a.slots⟩ else none
        | _ => none
      else none
    | _, _ => none
  | _ => none

/-- What `callOk` accepts, as propositions. -/
theorem callOk_cases {P : Program} {fns : List FnRec} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement}
    {seg : List HStmt} (hok : callOk P fns b r a st seg = some a') :
    ∃ i g ops r' v sp f args, seg = [i] ∧ i.inst = .base (.call g ops) ∧ recOf fns g = some r' ∧
      st.kind = .define v (.call sp f args #[]) ∧ r'.func? = some f ∧ args.size = r'.arity ∧
      ops.length = r'.params.length ∧ (∀ o ∈ args, (a.cls o.value).isSome) ∧
      (∀ p o, (p, o) ∈ r'.params.zip ops → paramOk r a args p o = true) ∧ v < b.values.size ∧
      valClass P b v = some r'.ret ∧
      ((i.dsts = [] ∧ r.val v = none ∧ a' = ⟨(v, r'.ret) :: a.dN, a.dU, a.slots⟩) ∨
        (∃ y t, i.dsts = [(y, t)] ∧ y ∉ a.dU ∧ r.val v = some (.var y) ∧
          a' = ⟨(v, r'.ret) :: a.dN, y :: a.dU, a.slots⟩)) := by
  unfold callOk at hok
  split at hok
  · next dsts g ops =>
    split at hok
    · next v sp f args effs r' hk hr =>
      split at hok
      · next hc =>
        obtain ⟨hf, he, hsz, hlen, hall, hps, hv, hcl⟩ := hc
        have he' : effs = #[] := Array.isEmpty_iff.mp he
        subst he'
        refine ⟨_, g, ops, r', v, sp, f, args, rfl, rfl, hr, hk, hf, hsz, hlen,
          fun o ho => by simpa using (Array.all_eq_true_iff_forall_mem.mp hall) o ho,
          fun p o hm => by simpa using (List.all_eq_true.mp hps) (p, o) hm, hv, hcl, ?_⟩
        split at hok
        · split at hok
          · next hvi => cases hok; exact .inl ⟨rfl, valIs_eq hvi, rfl⟩
          · cases hok
        · next y t =>
          split at hok
          · next hc =>
            cases hok
            exact .inr ⟨y, t, rfl, hc.1, valIs_eq hc.2, rfl⟩
          · cases hok
        · cases hok
      · cases hok
    · cases hok
  · cases hok

/-- `callOk` takes no statement that no U instruction carries. -/
theorem callOk_nil {P : Program} {fns : List FnRec} {b : Body} {r : FnRec} {a : Abs} {st : Statement} :
    callOk P fns b r a st [] = none := rfl

/-- An instruction `InstRun` runs is no call. -/
theorem InstRun.noCall {S : HSection} {I : ExecutionEnv} {env : HEnv} {hs : Fe.Sonatina.H.State} {i : HStmt}
    {o : BOut} (h : InstRun S I env hs i o) (g : String) (ops : List Fe.Sonatina.Operand) :
    i.inst ≠ .base (.call g ops) := by
  intro hc
  cases h with
  | step hi => rw [hc] at hi; simp [stepInst] at hi
  | exit hi => rw [hc] at hi; simp [stepInst] at hi
  | ub hi => rw [hc] at hi; simp [stepInst] at hi
  | alloca hi => rw [hc] at hi; cases hi
  | objAlloc hi => rw [hc] at hi; cases hi
  | malloc hi => rw [hc] at hi; cases hi
  | exhausted hi => rw [hc] at hi; cases hi

/-! ## Lists and arrays of operands -/

theorem list_mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length ∧ ∀ j : Nat, ys[j]? = xs[j]?.bind f
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    obtain ⟨hl, hj⟩ := list_mapM_getElem? hys'
    refine ⟨by simp [hl], fun j => ?_⟩
    cases j with
    | zero => simp [hy]
    | succ j => simpa using hj j

theorem list_mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).isSome = true) → ∃ ys, xs.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
    obtain ⟨ys, hys⟩ := list_mapM_isSome (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

theorem array_mapM_isSome {α β : Type} {f : α → Option β} {xs : Array α} (h : ∀ x ∈ xs, (f x).isSome = true) :
    ∃ ys : Array β, xs.mapM f = some ys ∧ ys.size = xs.size ∧ ∀ j : Nat, ys[j]? = xs[j]?.bind f := by
  obtain ⟨l, hl⟩ := list_mapM_isSome (xs := xs.toList) (fun x hx => h x (Array.mem_toList_iff.mp hx))
  obtain ⟨hlen, hj⟩ := list_mapM_getElem? hl
  refine ⟨l.toArray, ?_, by simp [hlen], fun j => by simpa using hj j⟩
  rw [Array.mapM_eq_mapM_toList, hl]
  rfl

/-! ## Spec steps of a call -/

section Steps

variable {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}

/-- `define v = call g(args)` of a body, with no effect argument: the step to the call's work item. -/
theorem stepTo_callWork {fr : Frame} {blk : Block} {id v : Nat} {sp : String} {g : FuncId} {args : Array Operand}
    {f : Func} {owner : Owner} {proj dimpl : Bool} {res : TypeId} {b : Body} {argv : Array Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id, .define v (.call sp g args #[])⟩) (hg : P.funcs[g]? = some f)
    (hk : f.kind = .body owner proj dimpl res b)
    (ha : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨{ fr with work := [.invoke v g argv #[] #[]] } :: rest⟩ s w := by
  unfold StepTo
  rw [step_atStmt P host h]
  simp only [execStatement, statementWork, hg, expectSome_some, pure_bind, ha, hk]
  rfl

/-- The call's work item, when `enter` ends the run with `e`: the step exits so. -/
theorem stepExits_invoke {fr : Frame} {blk : Block} {v : Nat} {g : FuncId} {argv : Array Value}
    {rest : List Frame} {s : InterpState} {w : World} {e : Exit World}
    (hb : fr.body.blocks[fr.block]? = some blk)
    (he : (((enter P host g argv #[]).run s).run).exec I w = some (.error e)) :
    StepExits P host I ⟨{ fr with work := [.invoke v g argv #[] #[]] } :: rest⟩ s w e := by
  unfold StepExits
  simp only [Sem.step, hb, expectSome_some, pure_bind, stepWork, go_map, go_bind, Fe.M.exec_bind]
  rw [he]

end Steps

/-! ## Soundness -/

/-- What a run of the callee `g` on the U values `vs`, from `G`, `s`, `w`, gives the spec, for the statement's
    soundness: its record in `fns` lowers a body, and a call of that body on arguments `ArgsRel` relates to `vs`, with no
    effect argument, under any caller frames, returns a value related to `vals`' first, in a ghost world as large and
    cells that keep the old ones, with `StRel` relating the world to `hs'`. -/
def CalleeRet (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (fns : List FnRec) (g : String)
    (vs : List Fe.Sonatina.H.Val) (G : W) (s : InterpState) (w : World) (vals : List Fe.Sonatina.H.Val)
    (hs' : Fe.Sonatina.H.State) : Prop :=
  ∀ r', recOf fns g = some r' → ∃ f func owner proj dimpl res body, r'.func? = some f ∧ P.funcs[f]? = some func ∧
    func.kind = .body owner proj dimpl res body ∧
    ∀ argv rest, ArgsRel G s r' argv #[] vs → ∃ G' x s' w', G ≤ G' ∧ CellsKeep s.cells.size s s' ∧
      ReturnsTo P host I f argv #[] rest s w x s' w' ∧ ValRel G' s' r'.ret x vals.head? ∧ StRel G' s' w' hs'

/-- The caller frames `rest` under a frame that halts are quiet: each has no work, holds no lane copies
    (`frameCopies`) and is at a block of its body.  The spec's `ReturnWord` unwinds through them (`unwind`, the
    `storeBacks` of `heldCopies`) to its `stop`; so each caller takes the unwind's two steps and stores nothing back.
    A revert does not unwind and needs none of this, but it is not exempted: one condition for every halt is simpler,
    and `Inv` gives it anyway for each caller parked at its call (`quiet_park`). -/
def Quiet (rest : List Frame) : Prop :=
  ∀ c ∈ rest, c.work = [] ∧ frameCopies c = #[] ∧ (c.body.blocks[c.block]?).isSome

theorem quiet_nil : Quiet [] := by
  intro c hc
  cases hc

/-- As `CalleeRet`, for a run of the callee that halts with `o`: a call of its body under quiet caller frames
    (`Quiet`) exits with an exit `o` matches. -/
def CalleeHalt (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (fns : List FnRec) (g : String)
    (vs : List Fe.Sonatina.H.Val) (G : W) (s : InterpState) (w : World) (o : Fe.Sonatina.H.Outcome) : Prop :=
  ∀ r', recOf fns g = some r' → ∃ f func owner proj dimpl res body, r'.func? = some f ∧ P.funcs[f]? = some func ∧
    func.kind = .body owner proj dimpl res body ∧
    ∀ argv rest, ArgsRel G s r' argv #[] vs → Quiet rest → ∃ e, ExitsWith P host I f argv #[] rest s w e ∧
      OutMatches o e

section Sound

variable {P : Program} {fns : List FnRec} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame}
  {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement} {w : World} {i : HStmt} {g : String}
  {ops : List Fe.Sonatina.Operand} {vs : List Fe.Sonatina.H.Val}

/-- The arguments of an accepted call: the spec's values, and `ArgsRel` relating them to the U call's. -/
theorem callOk_args {r' : FnRec} {args : Array Operand} (hinv : Inv G s base P b r fr env a)
    (hsz : args.size = r'.arity) (hlen : ops.length = r'.params.length) (hall : ∀ o ∈ args, (a.cls o.value).isSome)
    (hps : ∀ p o, (p, o) ∈ r'.params.zip ops → paramOk r a args p o = true)
    (ha : ops.mapM (evalOp env) = some vs) :
    ∃ argv, (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv ∧
      ArgsRel G s r' argv #[] vs := by
  obtain ⟨argv, hargv, hasz, hget⟩ := array_mapM_isSome (f := fun o : Operand => Fold.valP fr o.value) (xs := args)
    (fun o ho => by
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hall o ho)
      obtain ⟨y, hy, -⟩ := hinv.vals _ _ hc
      simp [Fold.valP, hy])
  obtain ⟨hvl, hvget⟩ := list_mapM_getElem? ha
  refine ⟨argv, Fold.array_mapM_some (fun o y h => Fold.value_eq (Fold.valP_some h)) hargv,
    by rw [hasz, hsz], by rw [hvl, hlen], fun j p x hp hx => ?_, fun _ _ h => by simp at h⟩
  rw [hvget j] at hx
  obtain ⟨o, hoj, hox⟩ := Option.bind_eq_some_iff.mp hx
  have hpo := hps p o (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hp, hoj⟩))
  unfold paramOk at hpo
  unfold InputRel
  split at hpo
  · next k hin =>
    rw [hin]
    split at hpo
    · next arg harg =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hpo
      obtain ⟨hcl, hvi⟩ := hpo
      obtain ⟨y, hy, hrel⟩ := hinv.vals _ _ hcl
      rw [valIs_eq hvi, Option.bind_some, hox] at hrel
      refine ⟨y, ?_, hrel⟩
      rw [hget k, harg]
      simp [Fold.valP, hy]
    · cases hpo
  · cases hpo

/-- C1, a call that returns: `Sim` of the statement, from the callee's return (`CalleeRet`). -/
theorem call_sound {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection}
    {rest : List Frame} {vals : List Fe.Sonatina.H.Val} {hs' : Fe.Sonatina.H.State} {env' : HEnv}
    (hok : callOk P fns b r a st [i] = some a') (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st)
    (hsi : i.inst = .base (.call g ops)) (ha : ops.mapM (evalOp env) = some vs)
    (hc : CalleeRet P (specHost regionLen creations) I fns g vs G s w vals hs')
    (hb : bindVals S.module.structs env i.dsts vals = some env') :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 (.cont env' hs') := by
  obtain ⟨i', g', ops', r', v, sp, f, args, hseg, hinst, hrec, hkind, hfun, hsz, hlen, hall, hps, hv, -, hres⟩ :=
    callOk_cases hok
  cases hseg
  rw [hsi] at hinst
  cases hinst
  obtain ⟨f', func, owner, proj, dimpl, res, body, hf', hfunc, hfk, hrun⟩ := hc r' hrec
  rw [hfun] at hf'
  cases hf'
  obtain ⟨id, kind⟩ := st
  simp only at hkind
  subst hkind
  obtain ⟨argv, hargv, hargs⟩ := callOk_args hinv hsz hlen hall hps ha
  obtain ⟨G', x, s', w', hG, hk, ⟨fr₀, s₀, w₀, frR, hent, hsteps, hatr⟩, hx, hrel'⟩ :=
    hrun argv ({ fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest) hargs
  have hv' : v < fr.env.size := hinv.envSize ▸ hv
  refine ⟨G', s', w', (fr.setVal v x).succ, hG, hk.mono hinv.baseLe,
    (Fold.steps_invoke hat hfunc hfk hargv hent).trans (hsteps.trans
      (Fold.steps_return hatr hinv.frOk hat.block hat.stmt hv')), rfl, rfl, ?_, hrel'⟩
  have hinv' := hinv.mono hG hk
  rcases hres with ⟨hd, hvn, rfl⟩ | ⟨y, t, hd, hy, hvy, rfl⟩
  · rw [hd] at hb
    have hvals : vals = [] := by
      unfold bindVals at hb
      split at hb
      · next hl =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.length_nil] at hl
        exact List.eq_nil_of_length_eq_zero hl.1.symm
      · cases hb
    subst hvals
    have henv := bindVals_nil hb
    subst henv
    refine Inv.setVal hinv' (fun _ _ => rfl) (fun _ h => h) hv ?_ (fun k hk => by rw [hvn] at hk; cases hk)
    rw [hvn]
    exact hx
  · rw [hd] at hb
    obtain ⟨hv1, rfl⟩ : ∃ hv1, vals = [hv1] := by
      unfold bindVals at hb
      split at hb
      · next hl =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.length_cons, List.length_nil] at hl
        exact List.length_eq_one_iff.mp hl.1.symm
      · cases hb
    have henv := bindVals_one hb
    subst henv
    refine Inv.setVal hinv' (fun j hj => insert_ne (fun he => hy (he ▸ hj))) (fun _ h => List.mem_cons_of_mem _ h)
      hv ?_ (fun k hk => by rw [hvy] at hk; cases hk; exact List.mem_cons_self)
    rw [hvy]
    simpa [evalOp] using hx

/-- A frame `Inv` relates holds no lane copy: it has no work, no pending call, no session and no borrow. -/
theorem Inv.noCopies (hinv : Inv G s base P b r fr env a) : frameCopies fr = #[] := by
  have hw := hinv.work
  have hp := hinv.pending
  have hb := hinv.borrows
  have hs := hinv.sessions
  clear hinv
  cases fr
  simp_all [frameCopies, workCopies, sessionsCopies]

/-- A caller parked at its call (`Fold.steps_invoke`'s frame) over quiet frames is quiet: it has no work (it has just
    made the call), and no lane copies, as `Inv` gives (the call's pending copies none, `sessions` and `borrows`
    empty); its block is the statement's (`AtStmt`). -/
theorem quiet_park {rest : List Frame} {v : ValueId} (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st)
    (hq : Quiet rest) : Quiet ({ fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest) := by
  have hb := hinv.borrows
  have hs := hinv.sessions
  have hblk := hat.block
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨rfl, ?_, by simp [hblk]⟩
    clear hinv hat hq hblk
    cases fr
    simp_all [frameCopies, workCopies, sessionsCopies]
  · exact hq c hc

/-- C1, a call that halts: `Sim` of the statement under quiet caller frames, from the callee's exit (`CalleeHalt`). -/
theorem callHalt_sound {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {rest : List Frame} {o : Fe.Sonatina.H.Outcome}
    (hok : callOk P fns b r a st [i] = some a') (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st)
    (hsi : i.inst = .base (.call g ops)) (ha : ops.mapM (evalOp env) = some vs)
    (hc : CalleeHalt P (specHost regionLen creations) I fns g vs G s w o) (hq : Quiet rest) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 (.halt o) := by
  obtain ⟨i', g', ops', r', v, sp, f, args, hseg, hinst, hrec, hkind, hfun, hsz, hlen, hall, hps, -, -, -⟩ :=
    callOk_cases hok
  cases hseg
  rw [hsi] at hinst
  cases hinst
  obtain ⟨f', func, owner, proj, dimpl, res, body, hf', hfunc, hfk, hrun⟩ := hc r' hrec
  rw [hfun] at hf'
  cases hf'
  obtain ⟨id, kind⟩ := st
  simp only at hkind
  subst hkind
  obtain ⟨argv, hargv, hargs⟩ := callOk_args hinv hsz hlen hall hps ha
  obtain ⟨e, hex, hm⟩ :=
    hrun argv ({ fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest) hargs (quiet_park hinv hat hq)
  refine ⟨e, ?_, hm⟩
  rcases hex with he | ⟨fr₀, s₀, w₀, m, s', w', hent, hsteps, hx⟩
  · exact ⟨_, s, w, .single (stepTo_callWork hat hfunc hfk hargv), stepExits_invoke hat.block he⟩
  · exact ⟨m, s', w', (Fold.steps_invoke hat hfunc hfk hargv hent).trans hsteps, hx⟩

end Sound

end Fe.Link2
