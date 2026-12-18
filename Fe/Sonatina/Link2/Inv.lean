import Fe.Sonatina.Link2.Roots
import Fe.Sonatina.Link2.FoldSound

/-!
# The invariant between statements (`s4/link2/POC-PLAN.md` §3.1, tips T2b, T4c2, T4c4)

The checker reads a body's statements in order, from a state `Abs`: the N values defined, the U values bound, and the
roots' state (`SlotAbs`, `Link2/Roots.lean`).  `Inv G s base P b r fr env a` relates the spec frame `fr` at a
statement boundary to the H environment `env` there, under that state: the frame has no work and nothing open; each
value of `a.dN` is defined and related, under the class `a.dN` gives it (`Abs.cls`, set by the template that defines
it, t4c4), to where the plan `r` holds it, in `a.dU` or as an immediate; its roots are related as `RootsInv` says,
which reads only U values of `a.dU`.  The frame's own cells are those from `base` on, the cells there were when its
call began.  Values outside `a.dN` are unconstrained: the checker reads none.

What a statement's soundness gives (`Sim`): from a frame `Inv` relates to the H environment and state, the spec's
steps to the frame after it, which `Inv` relates to the environment and state after the statement's U instructions,
in a ghost world as large and cells that keep those below `base`; or, for an H halt, a spec exit it matches.  One U
instruction other than a call, as `ExecBody` runs it: `InstRun`.

Every template's soundness gives `Sim` (`Link2/Templates.lean`, the slot templates' `Link2/Slots.lean`); `funcSim`
(`Link2/FuncSim.lean`) composes it through a body (`Sim.bind`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HEnv HSection HStmt BOut stepInst bindVals evalOp)

/-! ## Operands -/

/-- Two U operands are the same. -/
def opEq : Fe.Sonatina.Operand → Fe.Sonatina.Operand → Bool
  | .var a, .var b => a == b
  | .imm a x, .imm b y => a == b && x == y
  | _, _ => false

theorem opEq_eq {a b : Fe.Sonatina.Operand} (h : opEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [opEq]

/-- U holds the N value `v` as `o` (nowhere, for `none`). -/
def valIs (r : FnRec) (v : ValueId) (o : Option Fe.Sonatina.Operand) : Bool :=
  match r.val v, o with
  | none, none => true
  | some a, some b => opEq a b
  | _, _ => false

theorem valIs_eq {r : FnRec} {v : ValueId} {o : Option Fe.Sonatina.Operand} (h : valIs r v o = true) :
    r.val v = o := by
  unfold valIs at h
  cases hv : r.val v with
  | none =>
    cases o with
    | none => rfl
    | some b => simp [hv] at h
  | some a =>
    cases o with
    | none => simp [hv] at h
    | some b => simp only [hv] at h; exact congrArg some (opEq_eq h)

/-- U holds the N values `v` and `u` the same way. -/
def valEq (r : FnRec) (v u : ValueId) : Bool :=
  match r.val v, r.val u with
  | none, none => true
  | some a, some b => opEq a b
  | _, _ => false

theorem valEq_eq {r : FnRec} {v u : ValueId} (h : valEq r v u = true) : r.val v = r.val u := by
  unfold valEq at h
  cases hv : r.val v with
  | none =>
    cases hu : r.val u with
    | none => rfl
    | some b => simp [hv, hu] at h
  | some a =>
    cases hu : r.val u with
    | none => simp [hv, hu] at h
    | some b => simp only [hv, hu] at h; exact congrArg some (opEq_eq h)

/-! ## The checker's state and the invariant -/

/-- The checker's state between statements: the N values defined, each with its class, the U values bound, the roots'
    state, the must-written object/heap byte ranges `(uVal, offset, len)`, and the worst-case heap bytes requested
    so far (`spent`). -/
structure Abs where
  dN : List (ValueId × Class)
  dU : List Nat
  slots : SlotAbs
  written : List (Nat × Nat × Nat) := []
  spent : Nat := 0
  tags : List (Nat × Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-- The class of the defined N value `v` (its latest definition's). -/
def Abs.cls (a : Abs) (v : ValueId) : Option Class := a.dN.lookup v

@[simp] theorem Abs.cls_cons_self {v : ValueId} {c : Class} {dN : List (ValueId × Class)} {dU : List Nat}
    {slots : SlotAbs} {written : List (Nat × Nat × Nat)} {spent : Nat} {tags : List (Nat × Nat)} :
    (⟨(v, c) :: dN, dU, slots, written, spent, tags⟩ : Abs).cls v = some c := by
  simp [Abs.cls]

theorem Abs.mem_of_cls {a : Abs} {v : ValueId} {c : Class} (h : a.cls v = some c) : (v, c) ∈ a.dN := by
  obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.mp h
  rw [he]
  exact List.mem_append_right _ List.mem_cons_self

theorem Abs.cls_cons_ne {u v : ValueId} {c : Class} {dN : List (ValueId × Class)} {dU dU' : List Nat}
    {slots slots' : SlotAbs} {written written' : List (Nat × Nat × Nat)} {spent spent' : Nat}
    {tags tags' : List (Nat × Nat)} (h : u ≠ v) :
    (⟨(v, c) :: dN, dU, slots, written, spent, tags⟩ : Abs).cls u = (⟨dN, dU', slots', written', spent', tags'⟩ : Abs).cls u := by
  simp only [Abs.cls, List.lookup_cons, beq_false_of_ne h]

/-- The spec frame `fr`, at a statement boundary of the body `b`, against the H environment `env`, under the checker's
    state `a`, in the cells `s`, the frame's own from `base` on (see the header). -/
structure Inv (G : W) (s : InterpState) (base : Nat) (P : Program) (b : Body) (r : FnRec) (fr : Frame) (env : HEnv)
    (a : Abs) : Prop where
  work : fr.work = []
  pending : fr.pending = none
  borrows : fr.borrows = #[]
  sessions : fr.sessions = #[]
  vals : ∀ v c, a.cls v = some c → ∃ x, fr.env[v]? = some (some x) ∧ ValRel G s c x ((r.val v).bind (evalOp env))
  rho : ∀ v c, a.cls v = some c → ∀ (k : Nat), r.val v = some (.var k) → k ∈ a.dU
  roots : RootsInv G s base P b r fr a.slots env
  varsIn : ∀ j ∈ rootVars r a.slots, j ∈ a.dU
  body : fr.body = b
  flags : NoFlags b
  envSize : fr.env.size = b.values.size
  baseLe : base ≤ s.cells.size
  written : ∀ k off len, (k, off, len) ∈ a.written →
    k ∈ a.dU ∧ ∀ blk o, env[k]? = some (.ptr blk o) → (blk, o + off, o + off + len) ∈ G.written
  spent : G.spent ≤ a.spent
  extIn : ∀ v ∈ a.slots.extSnaps, (a.cls v).isSome
  extSnaps : ∀ v ∈ a.slots.extSnaps, a.dN.countP (·.1 == v) = 1 → ∀ c, a.cls v = some (.snap c) →
    ∃ cid path, fr.env[v]? = some (some (.ref (.cell cid path))) ∧
      (∀ k, ssaSlot b r k = true → ∀ id, fr.roots[k]? = some (some (.cell id [])) → cid ≠ id)
  tags : ∀ u k, (u, k) ∈ a.tags → u ∈ a.dU ∧ ∃ tb hs, env[u]? = some (.agg [.int tb k, .agg hs])

/-- An environment that agrees with `env` on `dU` evaluates the operands `dU` holds alike. -/
theorem bind_evalOp_agree {r : FnRec} {v : ValueId} {dU : List Nat} {env env' : HEnv}
    (hrho : ∀ k, r.val v = some (.var k) → k ∈ dU) (hag : ∀ k ∈ dU, env'[k]? = env[k]?) :
    (r.val v).bind (evalOp env') = (r.val v).bind (evalOp env) := by
  cases hv : r.val v with
  | none => rfl
  | some o =>
    cases o with
    | var k => simp [evalOp, hag k (hrho k hv)]
    | imm => rfl

/-- `Inv` after `v` is defined as `x` of class `c`, under an environment `env'` that agrees with `env` on `a.dU`, the U
    values bound after it `dU'`.  A value defined again is shadowed: `Abs.cls` reads its latest entry. -/
theorem Inv.setVal {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env env' : HEnv} {a : Abs} {dU' : List Nat} {v : ValueId} {x : Value} {c : Class}
    (h : Inv G s base P b r fr env a) (hag : ∀ k ∈ a.dU, env'[k]? = env[k]?) (hsub : ∀ k ∈ a.dU, k ∈ dU')
    (hv : v < b.values.size) (hx : ValRel G s c x ((r.val v).bind (evalOp env')))
    (hrho : ∀ k, r.val v = some (.var k) → k ∈ dU') :
    Inv G s base P b r (fr.setVal v x).succ env' { a with dN := (v, c) :: a.dN, dU := dU' } := by
  have hv' : v < fr.env.size := h.envSize ▸ hv
  refine ⟨rfl, h.pending, h.borrows, h.sessions, ?_, ?_, ((h.roots.setVal h.body).succ).agree
    (fun j hj => hag j (h.varsIn j hj)), fun j hj => hsub _ (h.varsIn j hj), h.body, h.flags, by simp [h.envSize],
    h.baseLe, fun k off len hw => ?_, h.spent, ?_, ?_, fun u k ht => ?_⟩
  · intro u cu hu
    simp only [succ_env]
    by_cases huv : u = v
    · subst huv
      simp only [Abs.cls_cons_self, Option.some.injEq] at hu
      subst hu
      exact ⟨x, setVal_env_self hv', hx⟩
    · rw [Abs.cls_cons_ne huv (dU' := a.dU) (slots' := a.slots) (written' := a.written) (spent' := a.spent) (tags' := a.tags)] at hu
      obtain ⟨y, hy, hr'⟩ := h.vals u cu hu
      refine ⟨y, by rw [setVal_env_ne huv]; exact hy, ?_⟩
      rwa [bind_evalOp_agree (h.rho u cu hu) hag]
  · intro u cu hu k hk
    by_cases huv : u = v
    · subst huv
      exact hrho k hk
    · rw [Abs.cls_cons_ne huv (dU' := a.dU) (slots' := a.slots) (written' := a.written) (spent' := a.spent) (tags' := a.tags)] at hu
      exact hsub _ (h.rho u cu hu k hk)
  · obtain ⟨hk, hwr⟩ := h.written k off len hw
    exact ⟨hsub k hk, fun blk o he => hwr blk o (by rwa [← hag k hk])⟩
  · intro u hu
    by_cases huv : u = v
    · subst huv; simp [Abs.cls]
    · rw [Abs.cls_cons_ne huv (dU' := a.dU) (slots' := a.slots) (written' := a.written) (spent' := a.spent) (tags' := a.tags)]
      exact h.extIn u hu
  · intro u hu hcnt cu hcu
    by_cases huv : u = v
    · subst huv
      have ⟨cu0, hcu0⟩ := Option.isSome_iff_exists.mp (h.extIn u hu)
      have hpos : 0 < a.dN.countP (·.1 == u) :=
        List.countP_pos_iff.mpr ⟨(u, cu0), Abs.mem_of_cls hcu0, by simp⟩
      simp only [List.countP_cons, beq_self_eq_true, ↓reduceIte] at hcnt
      omega
    · have hb : (v == u) = false := beq_false_of_ne (Ne.symm huv)
      simp only [List.countP_cons, hb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
      rw [Abs.cls_cons_ne huv (dU' := a.dU) (slots' := a.slots) (written' := a.written) (spent' := a.spent) (tags' := a.tags)] at hcu
      obtain ⟨cid, path, hfr, hne⟩ := h.extSnaps u hu hcnt cu hcu
      refine ⟨cid, path, by simp only [succ_env, setVal_env_ne huv]; exact hfr, fun k hk id hid => ?_⟩
      obtain ⟨id0, hfr0, -⟩ := h.roots.slots k hk
      have hsame := (h.roots.roots_setVal (v := v) (y := x) h.body).2 k hk _ hfr0
      simp only [succ_roots] at hid
      rw [hsame] at hid
      simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hid
      exact hne k hk id (hid ▸ hfr0)
  · obtain ⟨hu, tb, hs', he⟩ := h.tags u k ht
    exact ⟨hsub u hu, tb, hs', by rwa [hag u hu]⟩

/-- `Inv` at the next statement, nothing defined. -/
theorem Inv.succ {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} (h : Inv G s base P b r fr env a) : Inv G s base P b r fr.succ env a :=
  ⟨rfl, h.pending, h.borrows, h.sessions, h.vals, h.rho, h.roots.succ, h.varsIn, h.body, h.flags, h.envSize,
    h.baseLe, h.written, h.spent, h.extIn, h.extSnaps, h.tags⟩

/-- The frame of `Inv` at a statement of its block. -/
theorem Inv.atStmt {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} {blk : Block} {st : Statement} (h : Inv G s base P b r fr env a)
    (hb : b.blocks[fr.block]? = some blk) (hs : blk.statements[fr.stmt]? = some st) : AtStmt fr blk st :=
  ⟨h.body ▸ h.flags, h.body ▸ hb, hs, h.work⟩

/-- `Inv` in a larger ghost world and in cells that keep the old ones (after a call). -/
theorem Inv.mono {G G' : W} {s s' : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} (h : Inv G s base P b r fr env a) (hW : G ≤ G')
    (hk : CellsKeep s.cells.size s s' G G') (hsp : G'.spent ≤ a.spent) :
    Inv G' s' base P b r fr env a :=
  ⟨h.work, h.pending, h.borrows, h.sessions,
    fun v c hv => (h.vals v c hv).imp fun _ hc => ⟨hc.1, ValRel.mono hW hk _ hc.2⟩,
    h.rho, h.roots.mono hW hk, h.varsIn, h.body, h.flags, h.envSize, Nat.le_trans h.baseLe hk.1,
    fun k off len hw =>
      let ⟨hk', hwr⟩ := h.written k off len hw
      ⟨hk', fun blk o he => hW.2.2.1 _ (hwr blk o he)⟩,
    hsp, h.extIn, h.extSnaps, h.tags⟩

/-- The frame of `Inv` is one of the evaluator's. -/
theorem Inv.frOk {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} (h : Inv G s base P b r fr env a) : Fold.FrOk fr :=
  ⟨h.work, h.pending, h.sessions, h.borrows, h.body ▸ h.flags⟩

/-! ## What a statement's soundness gives -/

/-- One U instruction `i` other than a call, as `ExecBody` runs it from `env` and `hs`: on to the environment and state
    after it, or a halt. -/
inductive InstRun (S : HSection) (I : ExecutionEnv) (env : HEnv) (hs : Fe.Sonatina.H.State) (i : HStmt) :
    BOut → Prop
  | step {env' : HEnv} {hs' : Fe.Sonatina.H.State} {vals : List Fe.Sonatina.H.Val}
      (hi : stepInst S.ctx I env hs i.inst = .ok vals hs')
      (hb : bindVals S.module.structs env i.dsts vals = some env') : InstRun S I env hs i (.cont env' hs')
  | exit {e : Exit World} (hi : stepInst S.ctx I env hs i.inst = .exit e) :
      InstRun S I env hs i (.halt (.ends (.error e)))
  | ub (hi : stepInst S.ctx I env hs i.inst = .ub) : InstRun S I env hs i (.halt .ub)
  | alloca {env' : HEnv} {ty : Fe.Sonatina.Ty} {n addr : Nat} {fresh : List UInt8}
      (hi : i.inst = .base (.alloca ty)) (hn : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel ty = some n)
      (ha : Fe.Sonatina.H.AddrOk addr n) (hf : fresh.length = n)
      (hb : bindVals S.module.structs env i.dsts [.ptr hs.blocks.size 0] = some env') :
      InstRun S I env hs i (.cont env' (hs.alloc .alloca n addr fresh))
  | objAlloc {env' : HEnv} {ty : Fe.Sonatina.Ty} {n addr : Nat} {fresh : List UInt8}
      (hi : i.inst = .objAlloc ty) (hn : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel ty = some n)
      (ha : Fe.Sonatina.H.AddrOk addr n) (hf : fresh.length = n)
      (hb : bindVals S.module.structs env i.dsts [.ptr hs.blocks.size 0] = some env') :
      InstRun S I env hs i (.cont env' (hs.allocObj n addr fresh))
  | malloc {env' : HEnv} {o : Fe.Sonatina.Operand} {v : Fe.Sonatina.H.Val} {addr : Nat} {fresh : List UInt8}
      (hi : i.inst = .base (.malloc o)) (hv : evalOp env o = some v) (hsc : v.isScalar = true)
      (hbud : hs.heapReq + Fe.Sonatina.H.align32 (hs.word v) < Fe.Sonatina.H.heapBudget)
      (ha : Fe.Sonatina.H.AddrOk addr (hs.word v)) (hf : fresh.length = hs.word v)
      (hb : bindVals S.module.structs env i.dsts [.ptr hs.blocks.size 0] = some env') :
      InstRun S I env hs i (.cont env' { hs.alloc .malloc (hs.word v) addr fresh with
        heapReq := hs.heapReq + Fe.Sonatina.H.align32 (hs.word v) })
  | exhausted {o : Fe.Sonatina.Operand} {v : Fe.Sonatina.H.Val}
      (hi : i.inst = .base (.malloc o)) (hv : evalOp env o = some v) (hsc : v.isScalar = true)
      (hbud : Fe.Sonatina.H.heapBudget ≤ hs.heapReq + Fe.Sonatina.H.align32 (hs.word v)) :
      InstRun S I env hs i (.halt .exhausted)

/-- What the U run of `n` statements from the frame `fr` (`Inv` relating it under `a` before them, in the cells `s`
    and the world `w`) to the outcome `o` gives the spec: for `o = .cont env hs`, the spec's steps to the frame `n`
    statements on, which `Inv` relates to `env` under `a`, in a ghost world as large, cells that keep those below
    `base`, and a world `StRel` relates to `hs`; for a halt, an exit it matches, after steps. -/
def Sim (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (base : Nat) (b : Body) (r : FnRec)
    (rest : List Frame) (G : W) (s : InterpState) (w : World) (fr : Frame) (a : Abs) (n : Nat) : BOut → Prop
  | .cont env hs => ∃ G' s' w' fr', G ≤ G' ∧ CellsKeep base s s' G G' ∧
      Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧ fr'.block = fr.block ∧ fr'.stmt = fr.stmt + n ∧
      Inv G' s' base P b r fr' env a ∧ StRel G' s' w' hs
  | .halt out => ∃ e, (∃ m s' w', Steps P host I ⟨fr :: rest⟩ s w m s' w' ∧ StepExits P host I m s' w' e) ∧
      OutMatches out e

/-- `Sim` of no statement. -/
theorem Sim.refl {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame} {env : HEnv} {a : Abs}
    {hs : Fe.Sonatina.H.State} (hinv : Inv G s base P b r fr env a) (hrel : StRel G s w hs) :
    Sim P host I base b r rest G s w fr a 0 (.cont env hs) :=
  ⟨G, s, w, fr, W.le_refl G, CellsKeep.refl base s G, .refl _ _ _, rfl, rfl, hinv, hrel⟩

/-- A halt's `Sim` does not read the number of statements. -/
theorem Sim.halt {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame} {a : Abs} {n m : Nat}
    {out : Fe.Sonatina.H.Outcome} (h : Sim P host I base b r rest G s w fr a n (.halt out)) :
    Sim P host I base b r rest G s w fr a m (.halt out) := h

/-- `n₁` statements that go on, then `n₂` from where they lead. -/
theorem Sim.bind {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame} {a₁ a₂ : Abs} {n₁ n₂ : Nat}
    {env₁ : HEnv} {hs₁ : Fe.Sonatina.H.State} {o : BOut}
    (h₁ : Sim P host I base b r rest G s w fr a₁ n₁ (.cont env₁ hs₁))
    (h₂ : ∀ G' s' w' fr', G ≤ G' → CellsKeep base s s' G G' → fr'.block = fr.block → fr'.stmt = fr.stmt + n₁ →
      Inv G' s' base P b r fr' env₁ a₁ → StRel G' s' w' hs₁ → Sim P host I base b r rest G' s' w' fr' a₂ n₂ o) :
    Sim P host I base b r rest G s w fr a₂ (n₁ + n₂) o := by
  obtain ⟨G₁, s₁, w₁, fr₁, hG₁, hk₁, hst₁, hb₁, hn₁, hinv₁, hrel₁⟩ := h₁
  have h := h₂ G₁ s₁ w₁ fr₁ hG₁ hk₁ hb₁ hn₁ hinv₁ hrel₁
  cases o with
  | cont env hs =>
    obtain ⟨G₂, s₂, w₂, fr₂, hG₂, hk₂, hst₂, hb₂, hn₂, hinv₂, hrel₂⟩ := h
    exact ⟨G₂, s₂, w₂, fr₂, W.le_trans hG₁ hG₂, hk₁.trans hk₂ hG₁.2.2.2.1, hst₁.trans hst₂, hb₂.trans hb₁,
      by rw [hn₂, hn₁, Nat.add_assoc], hinv₂, hrel₂⟩
  | halt out =>
    obtain ⟨e, ⟨m, s', w', hst, hx⟩, hm⟩ := h
    exact ⟨e, ⟨m, s', w', hst₁.trans hst, hx⟩, hm⟩

end Fe.Link2
