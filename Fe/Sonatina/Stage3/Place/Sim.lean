import Fe.Sonatina.Stage3.Place.Inst
import Fe.Sonatina.Steps.Oracle
import Fe.Sonatina.Steps.Defined

/-!
# The simulation's vocabulary (S14, PLAN §5)

What the simulation of the lowered module (`SpillSim.lean`) fixes about a source function (`Fn`:
its translation context, frame, liveness certificate, the walk's positions, the fresh points of
rule E), how H's run of the rest of a block ends against the machine's result (`Tail`, `FRel`),
and the obligations of a function's terminators, block entries and entry (`TermObl`, `PhiObl`,
`EntryObl`) that the pattern lemmas (`Term.lean`) and the static facts of `check` discharge.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-! ## The walk, position by position -/

/-- The callee place of statement `s` among the places `cs` left, and the places left after it
    (as `walk` takes them). -/
def calleeOf (s : HStmt) (cs : List Nat) : Option Nat × List Nat :=
  if s.inst matches .base (.call ..) then (cs.head?, cs.tail) else (none, cs)

/-- The checking walk's machine block, statements and callee places before statement `i` of
    the statements `l`. -/
def walkTo (c : FCtx) (vm : VM) : List HStmt → Nat → List Stmt → List Nat → Nat →
    Option (Nat × List Stmt × List Nat)
  | _, mb, ms, cs, 0 => some (mb, ms, cs)
  | [], _, _, _, _ + 1 => none
  | s :: rest, mb, ms, cs, i + 1 =>
    match stmt c true vm s mb ms (calleeOf s cs).1 with
    | some (_, mb', ms', _) => walkTo c vm rest mb' ms' (calleeOf s cs).2 i
    | none => none

theorem walkTo_succ {c : FCtx} {vm : VM} : ∀ {l : List HStmt} {mb : Nat} {ms : List Stmt}
    {cs : List Nat} {i : Nat} {mb₁ : Nat} {ms₁ : List Stmt} {cs₁ : List Nat} {s : HStmt}
    {x : Nat × List Stmt × List Nat},
    walkTo c vm l mb ms cs i = some (mb₁, ms₁, cs₁) → l[i]? = some s →
    walkTo c vm l mb ms cs (i + 1) = some x →
    ∃ vm' mb₂ ms₂ ds, stmt c true vm s mb₁ ms₁ (calleeOf s cs₁).1 = some (vm', mb₂, ms₂, ds) ∧
      x = (mb₂, ms₂, (calleeOf s cs₁).2)
  | [], _, _, _, _, _, _, _, _, _, _, hs, _ => by simp at hs
  | t :: rest, mb, ms, cs, 0, mb₁, ms₁, cs₁, s, x, h₁, hs, h₂ => by
    simp only [walkTo, Option.some.injEq, Prod.mk.injEq] at h₁
    obtain ⟨rfl, rfl, rfl⟩ := h₁
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    simp only [walkTo] at h₂
    split at h₂
    · next vm' mb₂ ms₂ ds heq =>
      simp only [walkTo, Option.some.injEq] at h₂
      exact ⟨vm', mb₂, ms₂, ds, heq, h₂.symm⟩
    · cases h₂
  | t :: rest, mb, ms, cs, i + 1, mb₁, ms₁, cs₁, s, x, h₁, hs, h₂ => by
    simp only [walkTo] at h₁ h₂
    split at h₁
    · next heq =>
      rw [heq] at h₂
      exact walkTo_succ h₁ (by simpa using hs) h₂
    · cases h₁

theorem walkTo_le {c : FCtx} {vm : VM} : ∀ {l : List HStmt} {mb : Nat} {ms : List Stmt}
    {cs : List Nat} {i j : Nat}, i ≤ j → (walkTo c vm l mb ms cs j).isSome →
    (walkTo c vm l mb ms cs i).isSome
  | _, _, _, _, 0, _, _, _ => by simp [walkTo]
  | [], _, _, _, _ + 1, 0, hij, _ => absurd hij (by omega)
  | [], _, _, _, _ + 1, _ + 1, _, h => by simp [walkTo] at h
  | _ :: _, _, _, _, _ + 1, 0, hij, _ => absurd hij (by omega)
  | s :: rest, mb, ms, cs, i + 1, j + 1, hij, h => by
    simp only [walkTo] at h ⊢
    split
    · next heq =>
      rw [heq] at h
      exact walkTo_le (by omega) h
    · next heq => rw [heq] at h; exact h

/-! ## Machine computations that only bind -/

/-- `x` ends only by returning, in the world it started from. -/
def Quiet {α : Type} (x : FeM α) : Prop := ∀ I w r, x.exec I w = some r → ∃ a, r = .ok (a, w)

theorem Quiet.world {α : Type} {x : FeM α} (hx : Quiet x) {I : Fe.EVM.Env} {w w' : World} {a : α}
    (h : x.exec I w = some (.ok (a, w'))) : w = w' := by
  obtain ⟨b, hb⟩ := hx I w _ h
  simp only [Except.ok.injEq, Prod.mk.injEq] at hb
  exact hb.2.symm

theorem Quiet.pure {α : Type} (a : α) : Quiet (Pure.pure a : FeM α) := fun _ _ _ h => by
  simp only [Fe.M.exec_pure, Option.some.injEq] at h; exact ⟨a, h.symm⟩

theorem Quiet.stuck {α : Type} : Quiet (stuck : FeM α) := fun _ _ _ h => by cases h

theorem Quiet.bind {α β : Type} {x : FeM α} {k : α → FeM β} (hx : Quiet x)
    (hk : ∀ a, Quiet (k a)) : Quiet (x >>= k) := by
  intro I w r h
  simp only [Fe.M.exec_bind] at h
  cases hx0 : x.exec I w with
  | none => rw [hx0] at h; cases h
  | some r0 =>
    rw [hx0] at h
    obtain ⟨a, rfl⟩ := hx I w r0 hx0
    exact hk a I w r h

theorem Quiet.evalOperand (env : Env) (o : Operand) : Quiet (evalOperand env o) := by
  unfold Fe.Sonatina.evalOperand
  split
  · split
    · exact Quiet.pure _
    · exact Quiet.stuck
  · exact Quiet.pure _

theorem Quiet.mapM {α β : Type} {f : α → FeM β} (hf : ∀ a, Quiet (f a)) :
    ∀ l : List α, Quiet (l.mapM f)
  | [] => by simp only [List.mapM_nil]; exact Quiet.pure _
  | a :: l => by
    simp only [List.mapM_cons]
    exact Quiet.bind (hf a) fun b => Quiet.bind (Quiet.mapM hf l) fun bs => Quiet.pure _

theorem Quiet.bindEnv (env : Env) (dsts : List (Nat × Ty)) (vals : List Val) :
    Quiet (Fe.Sonatina.bind env dsts vals) := by
  unfold Fe.Sonatina.bind
  split
  · exact Quiet.pure _
  · exact Quiet.stuck

theorem Quiet.enter (env : Env) (prev : Option Nat) (b : Block) :
    Quiet (Fe.Sonatina.enter env prev b) := by
  unfold Fe.Sonatina.enter
  refine Quiet.bind (Quiet.mapM (fun phi => ?_) _) fun vals => Quiet.bindEnv _ _ _
  split
  · split
    · exact Quiet.evalOperand _ _
    · exact Quiet.stuck
  · exact Quiet.stuck

theorem enter_nil {b : Block} (h : b.phis = []) (env : Env) (prev : Option Nat) :
    Fe.Sonatina.enter env prev b = pure env := by
  simp only [Fe.Sonatina.enter, h, List.mapM_nil, pure_bind, List.map_nil, Fe.Sonatina.bind,
    List.length_nil, beq_self_eq_true, ite_true, List.zip_nil_left, List.foldl_nil]

/-! ## How H ends against the machine -/

theorem Excuses.of_ok {α β : Type} {o : Outcome} {a : α} (h : Excuses o (.ok a : Except (Exit World) α))
    (r : Except (Exit World) β) : Excuses o r := by
  rcases h with h | h | ⟨e, he, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · cases he

theorem Excuses.of_error {α β : Type} {o : Outcome} {e : Exit World}
    (h : Excuses o (.error e : Except (Exit World) α)) : Excuses o (.error e : Except (Exit World) β) := by
  rcases h with h | h | ⟨e', he, hm⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · simp only [Except.error.injEq] at he
    subst he
    exact Or.inr (Or.inr ⟨e, rfl, hm⟩)

/-- A run of `x >>= k` that ends, where `x` ends in an exit: it ends so. -/
theorem exec_bind_error {α β : Type} {x : FeM α} {k : α → FeM β} {I : Fe.EVM.Env} {w : World}
    {e : Exit World} (hx : x.exec I w = some (.error e)) : (x >>= k).exec I w = some (.error e) := by
  simp only [Fe.M.exec_bind, hx]

theorem exec_bind_ok {α β : Type} {x : FeM α} {k : α → FeM β} {I : Fe.EVM.Env} {w w' : World}
    {a : α} (hx : x.exec I w = some (.ok (a, w'))) : (x >>= k).exec I w = (k a).exec I w' := by
  simp only [Fe.M.exec_bind, hx]

/-- A run of `x >>= k` that ends: `x` ends, in an exit that is the whole run's, or in a value
    from which `k` ends as the whole run does. -/
theorem exec_bind_some {α β : Type} {x : FeM α} {k : α → FeM β} {I : Fe.EVM.Env} {w : World}
    {r : Except (Exit World) (β × World)} (h : (x >>= k).exec I w = some r) :
    (∃ e, x.exec I w = some (.error e) ∧ r = .error e) ∨
    ∃ a w', x.exec I w = some (.ok (a, w')) ∧ (k a).exec I w' = some r := by
  simp only [Fe.M.exec_bind] at h
  cases hx : x.exec I w with
  | none => rw [hx] at h; cases h
  | some r0 =>
    rw [hx] at h
    rcases r0 with e | ⟨a, w'⟩
    · simp only [Option.some.injEq] at h; exact Or.inl ⟨e, rfl, h.symm⟩
    · exact Or.inr ⟨a, w', rfl, h⟩

/-! ## The section and its functions -/

/-- What the simulation fixes about one source function: the function and its place, its
    translation context (`c.mf` is the machine function), its frame, its liveness certificate
    with the live sets of its points, the block each source block's region ends in, and each
    block's callee places (by block id). -/
structure Fn where
  f : HFunc
  k : Nat
  c : FCtx
  F : Frame
  L : Live
  pts : NatMap (List (List Nat))
  tb : NatMap Nat
  cs : Nat → List Nat
  /-- Block id ↦ whether the free pointer is fresh at its start (rule E; empty in a section with
      no exact-base malloc): where it was when the function started. -/
  fresh : NatMap Bool := .empty

/-- The free pointer is fresh at the start of block `id`. -/
def Fn.startFresh (fn : Fn) (id : Nat) : Bool := (fn.fresh.find? id).getD false

/-- The free pointer is fresh before statement `i` of block `b` (`fpFresh`). -/
def Fn.fp (fn : Fn) (b : HBlock) (i : Nat) : Bool :=
  fpFresh fn.c.frec fn.F.keeps fn.fresh b i

/-- The function has an exact-base malloc: it is the section entry, and the free pointer is the
    entry value when it starts. -/
def Fn.exactFn (fn : Fn) : Prop := fn.c.frec.hasExact fn.f = true

/-- Every return of the function ends fresh: the free pointer is where it was when the function
    started. -/
def Fn.retsFresh (fn : Fn) : Prop :=
  ∀ b ∈ fn.f.blocks, ∀ vs, b.term = .base (.ret vs) → fn.fp b b.body.length = true

/-- The machine block where the region of source block `b` starts. -/
def Fn.start (fn : Fn) (b : HBlock) : Option (Nat × Block) := do
  let mb ← fn.c.bm.find? b.id
  let mblk ← fn.c.mf.block? mb
  some (mb, mblk)

/-- The walk's state before statement `i` of block `b`. -/
def Fn.pos (fn : Fn) (b : HBlock) (i : Nat) : Option (Nat × List Stmt × List Nat) := do
  let (mb, mblk) ← fn.start b
  walkTo fn.c fn.F.vm b.body mb mblk.body (fn.cs b.id) i

/-- The values live before statement `i` of block `b` (and, at the body's length, before its
    terminator). -/
def Fn.live (fn : Fn) (b : HBlock) (i : Nat) : List Nat := ptsAt fn.pts b.id i

section defs

variable (P : HSection) (I : Fe.EVM.Env) (cM : Ctx) (S : SecFacts) (Dr : Derived)

/-- The function's results are derived (rule S8). -/
def Fn.dret (fn : Fn) : Bool := Dr.rets.contains fn.k

/-- Returned values, against the machine's: each machine value is the word of a related H value
    of the result type, an integer or a pointer into a heap block (rule S3: no value with
    origins is returned). -/
def RetRel (g : Ghost) (hst : H.State) (dret : Bool) (rets : List Ty) (valsH : List H.Val)
    (vals : List Val) : Prop :=
  List.Forall₂ (fun (v : H.Val) (mv : Val) => ∃ m, mv = Val.int 256 m ∧ VRel g S.z dret v m ∧
    ValOk hst v ∧ ∀ b o, v = .ptr b o → g.heap b) valsH vals ∧
  List.Forall₂ (fun (v : H.Val) (t : Ty) => v.fits t = true) valsH rets

/-- How a run of a function ends against the machine's result `r` of it, from ghost `g` and
    state `hst` at its start, and a free-pointer word `fe` there: H halts in an outcome that
    excuses `r`, or both return, related, the ghost extended, and a function whose returns end
    fresh returns the free pointer at `fe`. -/
def FRel (fn : Fn) (g : Ghost) (hst : H.State) (fe : Nat) (fo : FOut)
    (r : Except (Exit World) (List Val × World)) : Prop :=
  (∃ o, fo = .halt o ∧ Excuses o r) ∨
  ∃ vals w' valsH hst' g', r = .ok (vals, w') ∧ fo = .ret valsH hst' ∧ Inv S hst' w' g' ∧
    GhostLe fn.F.fpf g g' hst hst' ∧ RetRel S g' hst' (fn.dret Dr) fn.f.rets valsH vals ∧
    (fn.retsFresh → fpWord w'.memory = fe)

/-- What H's terminator of block `b` does from `env`, `st`, as an `ExecBlocks` rule needs. -/
def TermRun (f : HFunc) (b : HBlock) (env : HEnv) (st : H.State) (fo : FOut) : Prop :=
  (∃ d, stepTerm I env st b.term = .goto d ∧ ExecBlocks P I f env (some b.id) d st fo) ∨
  (∃ vals, stepTerm I env st b.term = .ret vals ∧ fo = .ret vals st) ∨
  (∃ o, stepTerm I env st b.term = .halt o ∧ fo = .halt o)

/-- H's run of the statements `rest` of block `b` and on, against the machine's result `r` of
    the function's run, for a function run that started at ghost `g₀` and state `hst₀`. -/
def Tail (fn : Fn) (g₀ : Ghost) (hst₀ : H.State) (fe : Nat) (b : HBlock) (rest : List HStmt)
    (envH : HEnv) (hst : H.State) (r : Except (Exit World) (List Val × World)) : Prop :=
  ∃ ob, ExecBody P I envH rest hst ob ∧ match ob with
    | .halt o => Excuses o r
    | .cont env₂ st₂ => ∃ fo, TermRun P I fn.f b env₂ st₂ fo ∧ FRel S Dr fn g₀ hst₀ fe fo r

/-- The relation on an edge into block `db` from `pH` (none at the function's entry): the
    values live into the block from there are related. -/
def EdgeRel (fn : Fn) (g : Ghost) (hst : H.State) (pH : Option Nat) (db : HBlock) (envH : HEnv)
    (envM : Env) : Prop :=
  match pH with
  | none => db.phis = [] ∧ EnvRel S.z fn.F g hst envH envM (liveGet fn.L db.id)
  | some p => ∃ pb ∈ fn.f.blocks, pb.id = p ∧ db.id ∈ pb.term.succs ∧
      EnvRel S.z fn.F g hst envH envM (liveOut fn.f fn.L pb)

/-- The machine's previous block is where the region of H's ends. -/
def PrevOk (fn : Fn) (pH prev : Option Nat) : Prop :=
  ∀ p, pH = some p → ∃ tp, fn.tb.find? p = some tp ∧ prev = some tp

/-- Arguments of a call to `fn`, against the machine's. -/
def ArgRel (fn : Fn) (g : Ghost) (hst : H.State) (vs : List H.Val) (args : List Val) : Prop :=
  vs.length = fn.f.params.length ∧ args.length = fn.f.params.length ∧
  ∀ (j : Nat) (p : Nat × Ty) (v : H.Val) (a : Val), fn.f.params[j]? = some p → vs[j]? = some v →
    args[j]? = some a → ∃ m, a = Val.int 256 m ∧ v.fits p.2 = true ∧ VRel g S.z (fn.F.D p.1) v m ∧ ValOk hst v ∧
      OrigOk g hst fn.F.R fn.F.fpf (origOf fn.F.O (.var p.1)) v

/-- The machine run of a diamond's template from block `mb`: its statements `ms` in `mb`, the
    branch on `cv`, the arm taken (the join itself, or a block without phis that jumps to it),
    the join's phis, and the template's statements `pre₂` at the start of the join's body. -/
def diaRun (O : Oracle) (mf : Func) (mb : Nat) (ms : List Stmt) (cv : Operand) (t₁ t₂ jn : Nat)
    (jb : Block) (pre₂ : List Stmt) (envM : Env) : FeM Env :=
  runBodyO O cM envM ms >>= fun env₁ => evalInt env₁ cv >>= fun p =>
    (if (if p.2 != 0 then t₁ else t₂) = jn then pure (env₁, mb)
     else match mf.block? (if p.2 != 0 then t₁ else t₂) with
       | some ab => runBodyO O cM env₁ ab.body >>= fun e => pure (e, if p.2 != 0 then t₁ else t₂)
       | none => stuck) >>= fun q => Fe.Sonatina.enter q.1 (some q.2) jb >>= fun e =>
    runBodyO O cM e pre₂

end defs

/-! ## The obligations of a function -/

section obl

variable (P : HSection) (I : Fe.EVM.Env) (cM : Ctx) (S : SecFacts) (Dr : Derived)

/-- Every block's terminator, with the machine statements left in the block its region ends in:
    H halts excusing the machine's result, or both go to related blocks, or both return. -/
def TermObl (fn : Fn) : Prop :=
  ∀ b ∈ fn.f.blocks, ∀ mb ms cs, fn.pos b b.body.length = some (mb, ms, cs) →
    fn.tb.find? b.id = some mb ∧ ∀ mblk, fn.c.mf.block? mb = some mblk →
    ∀ (O : Oracle) g hst w envH envM, Inv S hst w g →
      EnvRel S.z fn.F g hst envH envM (fn.live b b.body.length) →
      ∀ r, (runBodyO O cM envM ms >>= fun e => runTerm e mblk.term).exec I w = some r →
        (∃ o, stepTerm I envH hst b.term = .halt o ∧ Excuses o r) ∨
        (∃ envM' d' db dblk, r = .ok (.goto envM' d', w) ∧ stepTerm I envH hst b.term = .goto db.id ∧
          db ∈ fn.f.blocks ∧ fn.start db = some (d', dblk) ∧
          EdgeRel S fn g hst (some b.id) db envH envM') ∨
        (∃ vals w' valsH, r = .ok (.done vals, w') ∧ stepTerm I envH hst b.term = .ret valsH ∧
          Inv S hst w' g ∧ RetRel S g hst (fn.dret Dr) fn.f.rets valsH vals ∧ w' = w ∧
          ∃ ws, b.term = .base (.ret ws))

/-- Every block's entry: the machine's phis, entered from the block a source predecessor's
    region ends in, give related values to the values live at the start of its body. -/
def PhiObl (fn : Fn) : Prop :=
  ∀ db ∈ fn.f.blocks, ∀ mb mblk, fn.start db = some (mb, mblk) →
    ∀ pH prev g hst envH envM w env₁, EdgeRel S fn g hst pH db envH envM → PrevOk fn pH prev →
      (Fe.Sonatina.enter envM prev mblk).exec I w = some (.ok (env₁, w)) →
      ∃ envH₁, H.enter P.module.structs envH pH db = some envH₁ ∧ EnvRel S.z fn.F g hst envH₁ env₁ (fn.live db 0)

/-- The function's entry: the machine's entry is the region start of the source entry, or a
    block that only jumps there; related arguments bind related parameters. -/
def EntryObl (fn : Fn) : Prop :=
  ∃ e me be ebl, fn.f.blocks.head? = some e ∧ fn.c.mf.blocks.head? = some me ∧
    fn.start e = some (be, ebl) ∧ (me.id = be ∨ (me.phis = [] ∧ me.body = [] ∧ me.term = .jump be)) ∧
    ∀ args vs g hst envM w, ArgRel S fn g hst vs args →
      (Fe.Sonatina.bind {} fn.c.mf.params args).exec I w = some (.ok (envM, w)) →
      ∃ envH, bindVals P.module.structs {} fn.f.params vs = some envH ∧ EdgeRel S fn g hst none e envH envM

end obl

/-! ## The walk's positions and H's runs -/

section sim

variable {P : HSection} {I : Fe.EVM.Env} {S : SecFacts} {Dr : Derived}

theorem Fn.fp_succ {fn : Fn} {b : HBlock} {i : Nat} {s : HStmt} (hs : b.body[i]? = some s)
    (h : fn.fp b (i + 1) = true) : fn.fp b i = true ∧ bumpsAt fn.c.frec fn.F.keeps s = false := by
  unfold Fn.fp fpFresh at h ⊢
  rw [List.take_succ, hs] at h
  simp only [Option.toList_some, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
    Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem bumpsStmt_eq {F : Frame} {fr : FuncRec} (hbe : ∀ x, F.bumps x = fr.bumps x) (s : HStmt) :
    F.bumpsStmt s = bumpsAt fr F.keeps s := by
  unfold Frame.bumpsStmt bumpsAt
  split <;> simp_all

/-- The free pointer stays fresh across a statement that does not move it: the machine's step
    leaves the free-pointer word, and the statement is none that bumps, or a call to a function
    that keeps it. -/
theorem fp_step {S : SecFacts} {fn : Fn} {b : HBlock} {i : Nat} {s : HStmt} {g g' : Ghost}
    {hst hst' : H.State} {w w' : World} {fe : Nat}
    (hbe : ∀ x, fn.F.bumps x = fn.c.frec.bumps x)
    (hhp : fn.startFresh b.id = true → S.hasHeap = true) (hs : b.body[i]? = some s)
    (hI : Inv S hst w g) (hfr : fn.fp b i = true → fpWord w.memory = fe)
    (hlast : ((∀ callee args, s.inst ≠ .base (.call callee args)) →
      WriteLocalB g hst w w' ∧ NewLive fn.F g g' hst' ∧
        (fn.F.bumpsStmt s = false → WriteLocal g hst w w')) ∧
      ∀ callee args, s.inst = .base (.call callee args) → fn.F.keeps.contains callee = true →
        fpWord w'.memory = fpWord w.memory) :
    fn.fp b (i + 1) = true → fpWord w'.memory = fe := by
  intro h
  obtain ⟨h1, h2⟩ := Fn.fp_succ hs h
  have hbs : fn.F.bumpsStmt s = false := by rw [bumpsStmt_eq hbe]; exact h2
  by_cases hc : ∃ callee args, s.inst = .base (.call callee args)
  · obtain ⟨callee, args, hc⟩ := hc
    have hk : fn.F.keeps.contains callee = true := by
      simpa [Frame.bumpsStmt, hc] using hbs
    rw [hlast.2 callee args hc hk]
    exact hfr h1
  · have hnc : ∀ callee args, s.inst ≠ .base (.call callee args) := fun callee args e =>
      hc ⟨callee, args, e⟩
    have hh : S.hasHeap = true := by
      refine hhp ?_
      unfold Fn.fp fpFresh at h1
      simp only [Bool.and_eq_true] at h1
      exact h1.1
    rw [((hlast.1 hnc).2.2 hbs).fp_keep hI hh]
    exact hfr h1

/-- H's run of a block, from its entry and the run of its body and on. -/
theorem tail_blocks {fn : Fn} {g₀ : Ghost} {hst₀ : H.State} {fe : Nat} {b : HBlock}
    {envH envH₁ : HEnv} {pH : Option Nat} {hst : H.State}
    {r : Except (Exit World) (List Val × World)}
    (hb : fn.f.block? b.id = some b) (he : H.enter P.module.structs envH pH b = some envH₁)
    (ht : Tail P I S Dr fn g₀ hst₀ fe b b.body envH₁ hst r) :
    ∃ fo, ExecBlocks P I fn.f envH pH b.id hst fo ∧ FRel S Dr fn g₀ hst₀ fe fo r := by
  obtain ⟨ob, hbody, hk⟩ := ht
  cases ob with
  | halt o => exact ⟨.halt o, .bodyHalt hb he hbody, Or.inl ⟨o, rfl, hk⟩⟩
  | cont env₂ st₂ =>
    obtain ⟨fo, hrun, hfr⟩ := hk
    rcases hrun with ⟨d, hd, hr⟩ | ⟨vals, hv, rfl⟩ | ⟨o, ho, rfl⟩
    · exact ⟨fo, .goto hb he hbody hd hr, hfr⟩
    · exact ⟨_, .ret hb he hbody hv, hfr⟩
    · exact ⟨_, .halt hb he hbody ho, hfr⟩

/-- H halts at statement `s` of the rest `s :: rest`: its run of the rest halts so. -/
theorem tail_halt {fn : Fn} {g₀ : Ghost} {hst₀ : H.State} {fe : Nat} {b : HBlock} {envH : HEnv}
    {hst : H.State} {s : HStmt} {rest : List HStmt} {o : Outcome}
    {r : Except (Exit World) (List Val × World)}
    (hall : ∀ rest, ExecBody P I envH (s :: rest) hst (.halt o)) (hx : Excuses o r) :
    Tail P I S Dr fn g₀ hst₀ fe b (s :: rest) envH hst r := ⟨.halt o, hall rest, hx⟩

/-- The rest of the block from statement `s` on, from H's step at `s` and the rest after it. -/
theorem tail_step {fn : Fn} {g₀ : Ghost} {hst₀ : H.State} {fe : Nat} {b : HBlock}
    {envH envH' : HEnv} {hst hst' : H.State} {s : HStmt} {rest : List HStmt}
    {r : Except (Exit World) (List Val × World)}
    (hc : ∀ rest o, ExecBody P I envH' rest hst' o → ExecBody P I envH (s :: rest) hst o)
    (ht : Tail P I S Dr fn g₀ hst₀ fe b rest envH' hst' r) :
    Tail P I S Dr fn g₀ hst₀ fe b (s :: rest) envH hst r := by
  obtain ⟨ob, hbody, hk⟩ := ht
  exact ⟨ob, hc rest ob hbody, hk⟩

theorem drop_cons {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) :
    l.drop i = a :: l.drop (i + 1) := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  exact List.drop_eq_getElem_cons hi

theorem pos_zero {fn : Fn} {b : HBlock} {mb : Nat} {mblk : Block}
    (h : fn.start b = some (mb, mblk)) : fn.pos b 0 = some (mb, mblk.body, fn.cs b.id) := by
  simp only [Fn.pos, h, Option.bind_eq_bind, Option.bind_some, walkTo]

theorem start_block {fn : Fn} {b : HBlock} {mb : Nat} {mblk : Block}
    (h : fn.start b = some (mb, mblk)) : fn.c.mf.block? mb = some mblk := by
  simp only [Fn.start, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_, h1, _, h2, rfl, rfl⟩ := h
  exact h2

/-- The positions of block `b` that the walk reaches, one statement after another. -/
theorem pos_succ {fn : Fn} {b : HBlock} {i : Nat} {s : HStmt} {mb : Nat} {ms : List Stmt}
    {cs : List Nat} (hp : fn.pos b i = some (mb, ms, cs)) (hs : b.body[i]? = some s)
    (hw : (fn.pos b b.body.length).isSome) :
    ∃ vm' mb' ms' ds, stmt fn.c true fn.F.vm s mb ms (calleeOf s cs).1 = some (vm', mb', ms', ds) ∧
      fn.pos b (i + 1) = some (mb', ms', (calleeOf s cs).2) := by
  have hi : i < b.body.length := by
    rw [List.getElem?_eq_some_iff] at hs; exact hs.1
  unfold Fn.pos at hp hw ⊢
  cases hst : fn.start b with
  | none => rw [hst] at hp; cases hp
  | some st =>
    rw [hst] at hp hw
    simp only [Option.bind_eq_bind, Option.bind_some] at hp hw ⊢
    have h1 := walkTo_le (i := i + 1) (by omega) hw
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨vm', mb', ms', ds, h, rfl⟩ := walkTo_succ hp hs hx
    exact ⟨vm', mb', ms', ds, h, hx⟩

theorem head_block {mf : Func} {me : Block} (h : mf.blocks.head? = some me) :
    mf.block? me.id = some me := by
  unfold Func.block?
  cases hb : mf.blocks with
  | nil => rw [hb] at h; cases h
  | cons x xs =>
    rw [hb] at h
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp

theorem mem_of_head {α : Type} {l : List α} {a : α} (h : l.head? = some a) : a ∈ l := by
  cases l with
  | nil => cases h
  | cons x xs => simp only [List.head?_cons, Option.some.injEq] at h; subst h; simp

end sim

end Fe.Sonatina.Stage3.Place
