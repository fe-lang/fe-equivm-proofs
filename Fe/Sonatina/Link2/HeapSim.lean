import Fe.Sonatina.Link2.HeapOps
import Fe.Sonatina.Link2.Obj

/-!
# Statements that call a memory builtin, checked and sound

`heapOk` checks a statement `define v = call g(args)` of a memory builtin against the U instructions that carry it, on
the checker's state and the facts, and gives both after it.  `heapOk_sound` is `SimH`: `Sim`, and the facts hold after.

A statement of any other kind keeps its own rule: `Sim.heap` adds the facts to what that gives, by `factsStep_sound`.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HEnv HSection IRes BOut stepInst bindVals evalOp evmH MByte align32 heapBudget
  ExecBody)

/-! ## `Sim` with the facts -/

/-- `Sim`, and after a run that goes on the facts `F'`, of the blocks `β` and those made since. -/
def SimH (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (base : Nat) (b : Body) (r : FnRec)
    (rest : List Frame) (G : W) (s : InterpState) (w : World) (fr : Frame) (a : Abs) (n : Nat) (β : List Nat)
    (F' : AbsU) : BOut → Prop
  | .cont env hs => ∃ G' s' w' fr' β', G ≤ G' ∧ CellsKeep base s s' G G' ∧
      Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧ fr'.block = fr.block ∧ fr'.stmt = fr.stmt + n ∧
      Inv G' s' base P b r fr' env a ∧ StRel G' s' w' hs ∧ β <+: β' ∧ HFacts β' F' G' env hs
  | .halt out => ∃ e, (∃ m s' w', Steps P host I ⟨fr :: rest⟩ s w m s' w' ∧ StepExits P host I m s' w' e) ∧
      OutMatches out e

section SimH

variable {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {base : Nat} {b : Body}
  {r : FnRec} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame} {env : HEnv}
  {hs : Fe.Sonatina.H.State} {β : List Nat} {F F' : AbsU}

theorem SimH.sim {a : Abs} {n : Nat} {o : BOut} (h : SimH P host I base b r rest G s w fr a n β F' o) :
    Sim P host I base b r rest G s w fr a n o := by
  cases o with
  | cont env hs =>
    obtain ⟨G', s', w', fr', _, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
    exact ⟨G', s', w', fr', h1, h2, h3, h4, h5, h6, h7⟩
  | halt out => exact h

/-- What a rule without facts gives of one instruction, the facts run beside it. -/
theorem Sim.heap {a : Abs} {n : Nat} {i : HStmt} {o : BOut} (h : Sim P host I base b r rest G s w fr a n o)
    (hf : HFacts β F G env hs) (hrun : InstRun S I env hs i o) (hok : factsStep S.module.structs F i = some F') :
    SimH P host I base b r rest G s w fr a n β F' o := by
  cases o with
  | cont env' hs' =>
    obtain ⟨G', s', w', fr', h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨G', s', w', fr', β, h1, h2, h3, h4, h5, h6, h7, List.prefix_refl β, factsStep_sound hf hrun h1 hok⟩
  | halt out => exact h

theorem SimH.refl {a : Abs} (hinv : Inv G s base P b r fr env a) (hrel : StRel G s w hs) (hf : HFacts β F G env hs) :
    SimH P host I base b r rest G s w fr a 0 β F (.cont env hs) :=
  ⟨G, s, w, fr, β, W.le_refl G, CellsKeep.refl base s G, .refl _ _ _, rfl, rfl, hinv, hrel, List.prefix_refl β, hf⟩

theorem SimH.bind {a₁ a₂ : Abs} {F₁ F₂ : AbsU} {n₁ n₂ : Nat} {env₁ : HEnv} {hs₁ : Fe.Sonatina.H.State} {o : BOut}
    (h₁ : SimH P host I base b r rest G s w fr a₁ n₁ β F₁ (.cont env₁ hs₁))
    (h₂ : ∀ G' s' w' fr' β', G ≤ G' → CellsKeep base s s' G G' → fr'.block = fr.block → fr'.stmt = fr.stmt + n₁ →
      Inv G' s' base P b r fr' env₁ a₁ → StRel G' s' w' hs₁ → β <+: β' → HFacts β' F₁ G' env₁ hs₁ →
      SimH P host I base b r rest G' s' w' fr' a₂ n₂ β' F₂ o) :
    SimH P host I base b r rest G s w fr a₂ (n₁ + n₂) β F₂ o := by
  obtain ⟨G₁, s₁, w₁, fr₁, β₁, hG₁, hk₁, hst₁, hb₁, hn₁, hinv₁, hrel₁, hβ₁, hf₁⟩ := h₁
  have h := h₂ G₁ s₁ w₁ fr₁ β₁ hG₁ hk₁ hb₁ hn₁ hinv₁ hrel₁ hβ₁ hf₁
  cases o with
  | cont env hs =>
    obtain ⟨G₂, s₂, w₂, fr₂, β₂, hG₂, hk₂, hst₂, hb₂, hn₂, hinv₂, hrel₂, hβ₂, hf₂⟩ := h
    exact ⟨G₂, s₂, w₂, fr₂, β₂, W.le_trans hG₁ hG₂, hk₁.trans hk₂ hG₁.2.2.2.1, hst₁.trans hst₂, hb₂.trans hb₁,
      by rw [hn₂, hn₁, Nat.add_assoc], hinv₂, hrel₂, hβ₁.trans hβ₂, hf₂⟩
  | halt out =>
    obtain ⟨e, ⟨m, s', w', hst, hx⟩, hm⟩ := h
    exact ⟨e, ⟨m, s', w', hst₁.trans hst, hx⟩, hm⟩

end SimH

/-! ## Runs of the instructions of one statement -/

/-- The run of a statement's instructions, none a call. -/
inductive SegRun (S : HSection) (I : ExecutionEnv) : HEnv → List HStmt → Fe.Sonatina.H.State → BOut → Prop
  | nil {env : HEnv} {hs : Fe.Sonatina.H.State} : SegRun S I env [] hs (.cont env hs)
  | cons {env env₁ : HEnv} {i : HStmt} {is : List HStmt} {hs hs₁ : Fe.Sonatina.H.State} {o : BOut}
      (h : InstRun S I env hs i (.cont env₁ hs₁)) (hr : SegRun S I env₁ is hs₁ o) : SegRun S I env (i :: is) hs o
  | halt {env : HEnv} {i : HStmt} {is : List HStmt} {hs : Fe.Sonatina.H.State} {out : Fe.Sonatina.H.Outcome}
      (h : InstRun S I env hs i (.halt out)) : SegRun S I env (i :: is) hs (.halt out)

/-- A body's run through a statement's instructions, none a call: they go on and the rest runs, or they halt it. -/
theorem SegRun.of_execBody {S : HSection} {I : ExecutionEnv} {is : List HStmt} : ∀ {seg : List HStmt} {env : HEnv}
    {hs : Fe.Sonatina.H.State} {o : BOut}, (∀ i ∈ seg, ∀ g ops, i.inst ≠ .base (.call g ops)) →
    ExecBody S I env (seg ++ is) hs o →
    (∃ env₁ hs₁, SegRun S I env seg hs (.cont env₁ hs₁) ∧ ExecBody S I env₁ is hs₁ o) ∨
      ∃ out, o = .halt out ∧ SegRun S I env seg hs (.halt out)
  | [], env, hs, o, _, h => .inl ⟨env, hs, .nil, h⟩
  | i :: seg, env, hs, o, hc, h => by
    have hc' : ∀ i ∈ seg, ∀ g ops, i.inst ≠ .base (.call g ops) := fun j hj => hc j (List.mem_cons_of_mem _ hj)
    have go : ∀ {env₁ hs₁}, InstRun S I env hs i (.cont env₁ hs₁) → ExecBody S I env₁ (seg ++ is) hs₁ o →
        (∃ env₁ hs₁, SegRun S I env (i :: seg) hs (.cont env₁ hs₁) ∧ ExecBody S I env₁ is hs₁ o) ∨
          ∃ out, o = .halt out ∧ SegRun S I env (i :: seg) hs (.halt out) := fun hi hr => by
      rcases SegRun.of_execBody hc' hr with ⟨env₂, hs₂, h1, h2⟩ | ⟨out, h1, h2⟩
      · exact .inl ⟨env₂, hs₂, .cons hi h1, h2⟩
      · exact .inr ⟨out, h1, .cons hi h2⟩
    cases h with
    | step hi hb hr => exact go (.step hi hb) hr
    | exit hi => exact .inr ⟨_, rfl, .halt (.exit hi)⟩
    | ub hi => exact .inr ⟨_, rfl, .halt (.ub hi)⟩
    | alloca h1 h2 h3 h4 h5 hr => exact go (.alloca h1 h2 h3 h4 h5) hr
    | objAlloc h1 h2 h3 h4 h5 hr => exact go (.objAlloc h1 h2 h3 h4 h5) hr
    | malloc h1 h2 h3 h4 h5 h6 h7 hr => exact go (.malloc h1 h2 h3 h4 h5 h6 h7) hr
    | exhausted h1 h2 h3 h4 => exact .inr ⟨_, rfl, .halt (.exhausted h1 h2 h3 h4)⟩
    | call h1 => exact absurd h1 (hc i List.mem_cons_self _ _)
    | callHalt h1 => exact absurd h1 (hc i List.mem_cons_self _ _)

theorem SegRun.one {S : HSection} {I : ExecutionEnv} {env : HEnv} {i : HStmt} {hs : Fe.Sonatina.H.State} {o : BOut}
    (h : SegRun S I env [i] hs o) : InstRun S I env hs i o := by
  cases h with
  | cons h hr => cases hr; exact h
  | halt h => exact h

/-! ## The checker -/

/-- The builtin carried by one instruction, on the arguments `args`. -/
def heap1Ok (P : Program) (r : FnRec) (structs : List (String × List Fe.Sonatina.Ty)) (a : Abs) (F : AbsU)
    (v : ValueId) (bn : Fe.IR.Builtin) (res : TypeId) (args : List Fe.IR.Operand) (i : HStmt) : Option (Abs × AbsU) :=
  match heapInst bn i.inst, heapRes P bn res, stepU structs F i with
  | some ops, some c, some (F', _) =>
    if opsOk r a args ops && heapSide F i.inst then
      match i.dsts with
      | [] => if valIs r v none then some ({ a with dN := (v, c) :: a.dN }, F') else none
      | [(z, _)] =>
        if z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
          some ({ a with dN := (v, c) :: a.dN, dU := z :: a.dU }, F')
        else none
      | _ => none
    else none
  | _, _, _ => none

/-- `malloc`: `evm_malloc n`, and the pointer as an `i256`; the bytes it takes stay within `budget`. -/
def mallocOk (P : Program) (r : FnRec) (structs : List (String × List Fe.Sonatina.Ty)) (budget : Nat) (a : Abs)
    (F : AbsU) (v : ValueId) (res : TypeId) (args : List Fe.IR.Operand) : List HStmt → Option (Abs × AbsU)
  | [⟨[(z, t)], .base (.malloc n)⟩, ⟨[(u, t')], .base (.cast .ptrToInt (.var z') (.int 256))⟩] =>
    match stepU structs F ⟨[(z, t)], .base (.malloc n)⟩ with
    | some (F₁, k) =>
      if opsOk r a args [(n, false)] = true ∧ isPtrTy P res = true ∧ 0 < budget ∧ a.spent + k ≤ budget ∧ z' = z ∧
          z ∉ a.dU ∧ u ∉ z :: a.dU ∧ valIs r v (some (.var u)) = true then
        (factsStep structs F₁ ⟨[(u, t')], .base (.cast .ptrToInt (.var z) (.int 256))⟩).map fun F₂ =>
          ({ a with dN := (v, .memWord) :: a.dN, dU := u :: z :: a.dU, spent := a.spent + k }, F₂)
      else none
    | none => none
  | _ => none

/-- A statement that calls a memory builtin, against the instructions that carry it. -/
def heapOk (P : Program) (b : Body) (r : FnRec) (structs : List (String × List Fe.Sonatina.Ty)) (budget : Nat)
    (a : Abs) (F : AbsU) (st : Statement) (seg : List HStmt) : Option (Abs × AbsU) :=
  match st with
  | ⟨_, .define v (.call _ g args effs)⟩ =>
    match P.funcs[g]? with
    | some f => match f.kind with
      | .intrinsic (.builtin bn) ps res _ =>
        if effs.isEmpty = true ∧ ps.size = args.size ∧ ps.toList.all (wordParam P) = true ∧ v < b.values.size then
          match bn, seg with
          | .Malloc, seg => mallocOk P r structs budget a F v res args.toList seg
          | bn, [i] => heap1Ok P r structs a F v bn res args.toList i
          | _, _ => none
        else none
      | _ => none
    | none => none
  | _ => none

/-- A memory address under another name, by no instruction: a value forwarded, or cast from pointer to pointer. -/
def aliasOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (st : Statement) : Option Abs :=
  let same := fun (v u : ValueId) =>
    if v < b.values.size ∧ a.cls u = some .memWord ∧ valEq r v u = true then some { a with dN := (v, .memWord) :: a.dN }
    else none
  match st with
  | ⟨_, .define v (.forward u)⟩ => same v u.value
  | ⟨_, .define v (.pointerCast u dst)⟩ => if isPtrTy P dst then same v u.value else none
  | _ => none

/-! ## Soundness -/

section Sound

variable {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection}
  {base : Nat} {b : Body} {r : FnRec} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame}
  {env : HEnv} {hs : Fe.Sonatina.H.State} {β : List Nat} {F F' : AbsU} {a a' : Abs} {blk : Block}
  {id : Nat} {v : ValueId} {sp : String} {g : FuncId} {args : Array Fe.IR.Operand} {o : BOut}
  {bn : Fe.IR.Builtin} {ps : Array TypeId} {res : TypeId} {tyArgs : Array TypeId} {fn : Func}

theorem heapInst_nonHalt {i : HInst} {ops : List (Fe.Sonatina.Operand × Bool)} (h : heapInst bn i = some ops) :
    nonHaltBuiltin bn = true := by
  unfold heapInst at h
  split at h
  case h_11 =>
    simp only [Option.ite_none_right_eq_some] at h
    obtain ⟨⟨h, -⟩, -⟩ := h
    unfold logOf at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl
  case h_12 => cases h
  all_goals rfl

theorem OpsRel.cons_inv {ws : List Nat} {p : Fe.Sonatina.Operand} {q : Bool} {os : List (Fe.Sonatina.Operand × Bool)}
    (h : OpsRel G env ws ((p, q) :: os)) : ∃ n ns h, ws = n :: ns ∧ evalOp env p = some h ∧ WordRel G n h ∧
      (q = false → h = .int 256 n) ∧ OpsRel G env ns os := by
  cases ws with
  | nil => simp [OpsRel] at h
  | cons n ns =>
    obtain ⟨⟨h', h1, h2, h3⟩, h4⟩ := h
    exact ⟨n, ns, h', rfl, h1, h2, h3, h4⟩

theorem OpsRel.word_inv {ws : List Nat} {p : Fe.Sonatina.Operand} {os : List (Fe.Sonatina.Operand × Bool)}
    (h : OpsRel G env ws ((p, false) :: os)) : ∃ n ns, ws = n :: ns ∧ evalOp env p = some (.int 256 n) ∧
      n < 2 ^ 256 ∧ OpsRel G env ns os := by
  obtain ⟨n, ns, h', h1, h2, h3, h4, h5⟩ := h.cons_inv
  obtain rfl := h4 rfl
  exact ⟨n, ns, h1, h2, h3.2.2, h5⟩

theorem OpsRel.nil_inv {ws : List Nat} (h : OpsRel G env ws []) : ws = [] := by
  cases ws with
  | nil => rfl
  | cons => simp [OpsRel] at h

/-- `Inv` in a larger ghost world, in the same cells, the heap taken so far counted. -/
theorem Inv.grow {G' : W} {n : Nat} (h : Inv G s base P b r fr env a) (hG : G ≤ G') (ho : G'.objs = G.objs)
    (hn : G'.spent ≤ n) : Inv G' s base P b r fr env { a with spent := n } := by
  have hk : ∀ m, CellsKeep m s s G G' := fun m =>
    ⟨Nat.le_refl _, fun _ _ _ => rfl, fun e he _ => ⟨e, ho ▸ he, rfl⟩, fun _ _ x hx => ⟨x, hx⟩⟩
  exact ⟨h.work, h.pending, h.borrows, h.sessions,
    fun v c hv => (h.vals v c hv).imp fun _ hc => ⟨hc.1, ValRel.mono hG (hk _) _ hc.2⟩,
    h.rho, h.roots.mono hG (hk _), h.varsIn, h.body, h.flags, h.envSize, h.baseLe,
    fun k off len hw =>
      let ⟨hk', hwr⟩ := h.written k off len hw
      ⟨hk', fun blk o he => hG.2.2.1 _ (hwr blk o he)⟩,
    hn, h.extIn, h.extSnaps⟩

/-- `heapInst`'s pairs, each by its rule. -/
theorem heap1_rel {i : HStmt} {ops : List (Fe.Sonatina.Operand × Bool)} {c : Class} {k : Nat} {argv : Array Value}
    {ws : List Nat} (hi : heapInst bn i.inst = some ops) (hc : heapRes P bn res = some c)
    (hF : stepU S.module.structs F i = some (F', k)) (hside : heapSide F i.inst = true)
    (hargs : WordArgs P ps argv ws) (hops : OpsRel G env ws ops) (hf : HFacts β F G env hs) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) :
    InstRel (BuiltinRuns P regionLen creations bn ps res tyArgs argv I s w) β F' G s c i.dsts env o := by
  generalize hinst : i.inst = inst at hi
  unfold heapInst at hi
  split at hi
  case h_11 =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hi
    obtain ⟨⟨hb, rfl⟩, rfl⟩ := hi
    obtain ⟨_, _, _, rfl, hp, hw, -, hops⟩ := hops.cons_inv
    obtain ⟨_, _, rfl, hx, -, hops⟩ := hops.word_inv
    have : c = .erased := by
      unfold logOf at hb
      split at hb <;> simp only [Option.some.injEq, reduceCtorEq] at hb <;> subst hb <;>
        simpa [heapRes] using hc.symm
    subst this
    exact log_rel hb hinst hargs hf hrel hp hw hx hops hF hrun
  case h_12 => cases hi
  all_goals
    simp only [Option.some.injEq] at hi
    subst hi
    simp only [heapRes, Option.ite_none_right_eq_some, Option.some.injEq] at hc
    obtain ⟨_, _, _, rfl, hp, hw, -, hops⟩ := hops.cons_inv
  · obtain ⟨_, _, rfl, hx, hn, hops⟩ := hops.word_inv
    obtain rfl := hops.nil_inv
    subst hc
    exact mstore_rel hinst hargs hf hrel hp hw hx hn hF hrun
  · obtain ⟨_, _, rfl, hx, hn, hops⟩ := hops.word_inv
    obtain rfl := hops.nil_inv
    subst hc
    exact mstore8_rel hinst hargs hf hrel hp hw hx hF hrun
  · obtain ⟨_, _, rfl, hx, hn, hops⟩ := hops.word_inv
    obtain rfl := hops.nil_inv
    subst hc
    exact zeroMem_rel hinst hargs hf hrel hp hw hx hF hrun
  · obtain ⟨_, _, _, rfl, hq, hw', -, hops⟩ := hops.cons_inv
    obtain ⟨_, _, rfl, hx, hn, hops⟩ := hops.word_inv
    obtain rfl := hops.nil_inv
    subst hc
    exact mcopy_rel hinst hargs hf hrel hp hw hq hw' hx hF hrun
  · obtain ⟨_, _, rfl, hq, -, hops⟩ := hops.word_inv
    obtain ⟨_, _, rfl, hx, hn, hops⟩ := hops.word_inv
    obtain rfl := hops.nil_inv
    subst hc
    exact outCopy_rel (.inl ⟨rfl, rfl, rfl⟩) hinst hargs hf hrel hp hw hq hx hF hrun
  · obtain ⟨_, _, rfl, hq, -, hops⟩ := hops.word_inv
    obtain ⟨_, _, rfl, hx, hn, hops⟩ := hops.word_inv
    obtain rfl := hops.nil_inv
    subst hc
    exact outCopy_rel (.inr ⟨rfl, rfl, rfl⟩) hinst hargs hf hrel hp hw hq hx hF hrun
  · obtain ⟨_, _, rfl, hq, -, hops⟩ := hops.word_inv
    obtain ⟨_, _, rfl, hx, hn, hops⟩ := hops.word_inv
    obtain rfl := hops.nil_inv
    subst hc
    exact returnDataCopy_rel hinst hargs hf hrel hp hw hq hx hF hrun
  · obtain rfl := hops.nil_inv
    obtain ⟨hres, rfl⟩ := hc
    exact mload_rel hinst hargs hres hf hrel hp hw hF hrun
  · obtain ⟨_, _, rfl, hx, hn, hops⟩ := hops.word_inv
    obtain rfl := hops.nil_inv
    obtain ⟨hres, rfl⟩ := hc
    exact keccak_rel hinst hargs hres hf hrel hp hw hx hF hrun
  · obtain ⟨_, _, rfl, hx, hn, hops⟩ := hops.word_inv
    obtain rfl := hops.nil_inv
    obtain ⟨hres, rfl⟩ := hc
    exact ptrOffset_rel hinst hargs hres hf hrel hp hw hx hside hF hrun

/-- `Inv.setVal`, where U holds the value as a new one or not at all. -/
theorem Inv.binds {env' : HEnv} {x : Value} {c : Class} {dsts : List (Nat × Fe.Sonatina.Ty)}
    (h : Inv G s base P b r fr env a) (hv : v < b.values.size) (hb : Binds G s c x dsts env env') :
    (dsts = [] → r.val v = none → Inv G s base P b r (fr.setVal v x).succ env' { a with dN := (v, c) :: a.dN }) ∧
      ∀ z ty, dsts = [(z, ty)] → z ∉ a.dU → r.val v = some (.var z) →
        Inv G s base P b r (fr.setVal v x).succ env' { a with dN := (v, c) :: a.dN, dU := z :: a.dU } := by
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨z, ty, hz, rfl, rfl, hx⟩
  · refine ⟨fun _ hn => ?_, fun _ _ h => by cases h⟩
    exact h.setVal (fun _ _ => rfl) (fun _ hk => hk) hv (by rw [hn]; simp [ValRel])
      (fun k hk => by rw [hn] at hk; cases hk)
  · refine ⟨fun h => by (cases h), fun z' ty' hd hzU hn => ?_⟩
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hd
    obtain ⟨rfl, rfl⟩ := hd
    refine h.setVal (fun k hk => insert_ne (fun he => hzU (he ▸ hk))) (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_
    · rw [hn]
      simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
      exact hx
    · intro k hk
      rw [hn] at hk
      cases hk
      exact List.mem_cons_self

theorem CellsKeep.same {m : Nat} {G' : W} (h : G'.objs = G.objs) : CellsKeep m s s G G' :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun e he _ => ⟨e, h ▸ he, rfl⟩, fun _ _ x hx => ⟨x, hx⟩⟩

/-- A builtin carried by one instruction. -/
theorem heap1_sound {i : HStmt} (hok : heap1Ok P r S.module.structs a F v bn res args.toList i = some (a', F'))
    (hsz : ps.size = args.size) (hpar : ps.toList.all (wordParam P) = true) (hv : v < b.values.size)
    (hfn : P.funcs[g]? = some fn) (hk : fn.kind = .intrinsic (.builtin bn) ps res tyArgs)
    (hinv : Inv G s base P b r fr env a) (hf : HFacts β F G env hs)
    (hat : AtStmt fr blk ⟨id, .define v (.call sp g args #[])⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) :
    SimH P (specHost regionLen creations) I base b r rest G s w fr a' 1 β F' o := by
  unfold heap1Ok at hok
  split at hok
  swap; · cases hok
  next ops c F₁ k hi hc hF =>
  split at hok
  swap; · cases hok
  next hcond =>
  simp only [Bool.and_eq_true] at hcond
  obtain ⟨hops, hside⟩ := hcond
  obtain ⟨vs, ws, hvs, hl, hws, hor⟩ := opsOk_rel hinv hrel hops
  have hargs : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure vs.toArray := by
    rw [Array.mapM_eq_mapM_toList, hvs]; rfl
  have hwa : WordArgs P ps vs.toArray ws :=
    ⟨by simpa [hl] using hsz, fun p hp => List.all_eq_true.mp hpar p hp, by simpa using hws⟩
  have hR := heap1_rel (tyArgs := tyArgs) (regionLen := regionLen) (creations := creations) hi hc hF hside hwa hor hf
    hrel hrun
  have hnh := heapInst_nonHalt hi
  cases o with
  | halt out =>
    obtain ⟨e, he, hm⟩ := hR
    exact ⟨e, ⟨_, _, _, .refl _ _ _, stepExits_builtin hat hfn hk hnh hargs hwa.scalar he⟩, hm⟩
  | cont env' hs' =>
    obtain ⟨x, w', G', hx, hG, ho, hsp, hrel', hf', hb⟩ := hR
    have hst := stepTo_builtin (rest := rest) hat hfn hk hnh hargs hwa.scalar hx (by rw [hinv.envSize]; exact hv)
    have hinv' : Inv G' s base P b r fr env a := hinv.mono hG (.same ho) (by rw [hsp]; exact hinv.spent)
    obtain ⟨h1, h2⟩ := hinv'.binds hv hb
    split at hok
    · next hd =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hok
      obtain ⟨hn, rfl, rfl⟩ := hok
      exact ⟨G', s, w', _, β, hG, .same ho, .single hst, rfl, rfl, h1 hd (valIs_eq hn), hrel',
        List.prefix_refl β, hf'⟩
    · next z ty hd =>
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hok
      obtain ⟨⟨hz, hn⟩, rfl, rfl⟩ := hok
      exact ⟨G', s, w', _, β, hG, .same ho, .single hst, rfl, rfl, h2 z ty hd hz (valIs_eq hn), hrel',
        List.prefix_refl β, hf'⟩
    · cases hok

/-- `malloc`, within the function's budget. -/
theorem malloc_sound {budget : Nat} {seg : List HStmt}
    (hok : mallocOk P r S.module.structs budget a F v res args.toList seg = some (a', F'))
    (hsz : ps.size = args.size) (hpar : ps.toList.all (wordParam P) = true) (hv : v < b.values.size)
    (hfn : P.funcs[g]? = some fn) (hk : fn.kind = .intrinsic (.builtin .Malloc) ps res tyArgs)
    (hinv : Inv G s base P b r fr env a) (hf : HFacts β F G env hs)
    (hat : AtStmt fr blk ⟨id, .define v (.call sp g args #[])⟩) (hrel : StRel G s w hs)
    (hbd : 0 < budget → G.req0 + budget < heapBudget) (hrun : SegRun S I env seg hs o) :
    SimH P (specHost regionLen creations) I base b r rest G s w fr a' 1 β F' o := by
  unfold mallocOk at hok
  split at hok
  swap; · cases hok
  next z t n u t' z' =>
  split at hok
  swap; · cases hok
  next F₁ k hF =>
  simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.mk.injEq] at hok
  obtain ⟨⟨hops, hres, hb0, hbk, rfl, hz, hu, hvu⟩, F₂, hF₂, rfl, rfl⟩ := hok
  obtain ⟨vs, ws, hvs, hl, hws, hor⟩ := opsOk_rel hinv hrel hops
  obtain ⟨m, _, rfl, hn, hm, hor⟩ := hor.word_inv
  obtain rfl := hor.nil_inv
  have hargs : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure vs.toArray := by
    rw [Array.mapM_eq_mapM_toList, hvs]; rfl
  have hwa : WordArgs P ps vs.toArray [m] :=
    ⟨by simpa [hl] using hsz, fun p hp => List.all_eq_true.mp hpar p hp, by simpa using hws⟩
  -- what `stepU` says of the allocation
  obtain ⟨rfl, hF₁⟩ : k = align32 m ∧
      F₁ = { vals := bindFacts [(z', t)] [.ptr F.blks.length 0] F.vals, blks := F.blks ++ [.heap m []] } := by
    simp only [stepU] at hF
    have ha := hf.evalOp hn
    split at hF
    · next bb kk hop =>
      rw [hop] at ha
      simp only [AHolds] at ha
      simp only [Option.some.injEq, Prod.mk.injEq] at hF
      obtain ⟨-, rfl⟩ := ha
      exact ⟨hF.2.symm, hF.1.symm⟩
    · cases hF
  have hreq : hs.heapReq + align32 m < heapBudget := by
    have h1 := hrel.req
    have h2 := hinv.spent
    have h3 := hbd hb0
    omega
  -- the allocation
  have key : ∀ {env₁ hs₁}, InstRun S I env hs ⟨[(z', t)], .base (.malloc n)⟩ (.cont env₁ hs₁) →
      ∃ addr fresh, fresh.length = m ∧ env₁ = env.insert z' (.ptr hs.blocks.size 0) ∧
        bindVals S.module.structs env [(z', t)] [.ptr hs.blocks.size 0] = some env₁ ∧
        hs₁ = { hs.alloc .malloc m addr fresh with heapReq := hs.heapReq + align32 m } := by
    intro env₁ hs₁ h
    cases h with
    | step hi => simp [stepInst] at hi
    | alloca hi | objAlloc hi => simp at hi
    | malloc hi hv' hsc hbud ha hfr hbv =>
      simp only [HInst.base.injEq, Fe.Sonatina.Inst.malloc.injEq] at hi
      subst hi
      rw [hn] at hv'
      cases hv'
      exact ⟨_, _, hfr, bindVals_one hbv, hbv, rfl⟩
  cases hrun with
  | halt h =>
    cases h with
    | exit hi | ub hi => simp [stepInst] at hi
    | exhausted hi hv' hsc hbud =>
      simp only [HInst.base.injEq, Fe.Sonatina.Inst.malloc.injEq] at hi
      subst hi
      rw [hn] at hv'
      cases hv'
      exact absurd hbud (Nat.not_le.mpr hreq)
  | cons h hr =>
    obtain ⟨addr, fresh, hfr, henv₁, hbv, rfl⟩ := key h
    obtain ⟨hlt, hG, hrel', hx⟩ := hrel.allocHeap (addr := addr) hreq hfr
    have hf₁ := hf.malloc (addr := addr) (req := hs.heapReq + align32 m) (fresh := fresh) hG
      ⟨_, List.mem_cons_self, rfl, rfl⟩ hbv
    rw [← hF₁] at hf₁
    have hr := hr.one
    have he : evalOp (env.insert z' (.ptr hs.blocks.size 0)) (.var z') = some (.ptr hs.blocks.size 0) :=
      Std.TreeMap.getElem?_insert_self
    rw [← henv₁] at he
    obtain ⟨env₂, rfl, hbv₂⟩ := hr.of_ok (vals := [.ptr hs.blocks.size 0])
        (hs' := { hs.alloc .malloc m addr fresh with heapReq := hs.heapReq + align32 m }) (by
      have hty : Fe.Sonatina.H.Ty.value (.int 256) = true := by decide
      simp [stepInst, he, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.castVal, hty])
    have hf₂ := factsStep_sound hf₁ hr (W.le_refl _) hF₂
    have henv₂ := bindVals_one hbv₂
    simp only [List.mem_cons, not_or] at hu
    have hag : ∀ k ∈ a.dU, env₂[k]? = env[k]? := fun k hk => by
      have h1 : u ≠ k := fun he => hu.2 (by rw [he]; exact hk)
      have h2 : z' ≠ k := fun he => hz (by rw [he]; exact hk)
      rw [henv₂, insert_ne h1, henv₁, insert_ne h2]
    have hex := exec_malloc (P := P) (tyArgs := tyArgs) (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) hwa hres hlt
    have hst := stepTo_builtin (rest := rest) hat hfn hk rfl hargs hwa.scalar hex (by rw [hinv.envSize]; exact hv)
    have hinv₁ := hinv.grow (n := a.spent + align32 m) hG rfl (Nat.add_le_add_right hinv.spent _)
    refine ⟨_, s, _, _, _, hG, .same rfl, .single hst, rfl, rfl, ?_, hrel', List.prefix_append β _, hf₂⟩
    refine hinv₁.setVal hag (fun k hk => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)) hv ?_ ?_
    · rw [valIs_eq hvu]
      simp only [Option.bind_some, evalOp, henv₂, Std.TreeMap.getElem?_insert_self]
      exact hx
    · intro k hk
      rw [valIs_eq hvu] at hk
      cases hk
      exact List.mem_cons_self

/-- **A statement that calls a memory builtin**: the run of its instructions gives the spec's step, and the facts after
    it hold. -/
theorem heapOk_sound {budget : Nat} {st : Statement} {seg : List HStmt}
    (hok : heapOk P b r S.module.structs budget a F st seg = some (a', F')) (hinv : Inv G s base P b r fr env a)
    (hf : HFacts β F G env hs) (hat : AtStmt fr blk st) (hrel : StRel G s w hs)
    (hbd : 0 < budget → G.req0 + budget < heapBudget) (hrun : SegRun S I env seg hs o) :
    SimH P (specHost regionLen creations) I base b r rest G s w fr a' 1 β F' o := by
  unfold heapOk at hok
  split at hok
  swap; · cases hok
  split at hok
  swap; · cases hok
  next f hfn =>
  split at hok
  swap; · cases hok
  next hk =>
  simp only [Option.ite_none_right_eq_some] at hok
  obtain ⟨⟨heff, hsz, hpar, hv⟩, hok⟩ := hok
  obtain rfl := Array.isEmpty_iff.mp heff
  split at hok
  · exact malloc_sound hok hsz hpar hv hfn hk hinv hf hat hrel hbd hrun
  · exact heap1_sound hok hsz hpar hv hfn hk hinv hf hat hrel hrun.one
  · cases hok

theorem aliasOk_sound {host : Fe.Host.Host Env World} {st : Statement} (hok : aliasOk P b r a st = some a')
    (hinv : Inv G s base P b r fr env a) (hf : HFacts β F G env hs) (hat : AtStmt fr blk st) (hrel : StRel G s w hs) :
    SimH P host I base b r rest G s w fr a' 1 β F (.cont env hs) := by
  have key : ∀ {v u : Nat} {x : Value}, v < b.values.size ∧ a.cls u = some .memWord ∧ valEq r v u = true →
      ValRel G s .memWord x ((r.val u).bind (evalOp env)) →
      Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v x).succ :: rest⟩ s w →
      SimH P host I base b r rest G s w fr { a with dN := (v, .memWord) :: a.dN } 1 β F (.cont env hs) := by
    intro v u x ⟨hv, hc, he⟩ hx hst
    refine ⟨G, s, w, _, β, W.le_refl G, .refl base s G, hst, rfl, rfl, ?_, hrel, List.prefix_refl β, hf⟩
    exact hinv.setVal (fun _ _ => rfl) (fun _ h => h) hv (by rw [valEq_eq he]; exact hx)
      (fun k hk => hinv.rho u _ hc k (valEq_eq he ▸ hk))
  unfold aliasOk at hok
  split at hok
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hok
    obtain ⟨hc, rfl⟩ := hok
    obtain ⟨x, hx, hr⟩ := hinv.vals _ _ hc.2.1
    exact key hc hr (.single (stepTo_forward P host I hat hx (by rw [hinv.envSize]; exact hc.1)))
  · next _ v u dst =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hok
    obtain ⟨hp, hc, rfl⟩ := hok
    obtain ⟨x, hx, hr⟩ := hinv.vals _ _ hc.2.1
    obtain ⟨ti, hti, e, sp, hk⟩ : ∃ ti, P.types[dst]? = some ti ∧ ∃ e sp, ti.kind = .ptr e sp := by
      unfold isPtrTy at hp
      split at hp
      · next ti hti =>
        split at hp
        · next e sp hk => exact ⟨ti, hti, e, sp, hk⟩
        · cases hp
      · cases hp
    have hv : v < fr.env.size := by rw [hinv.envSize]; exact hc.1
    cases hh : (r.val u.value).bind (evalOp env) with
    | none => rw [hh] at hr; cases x <;> simp only [ValRel] at hr
    | some h =>
      rw [hh] at hr
      obtain ⟨n, hn, -⟩ := memWord_rel hrel hr
      cases x <;> cases h <;> simp only [ValRel] at hr
      · next blk o =>
        obtain ⟨e, he, hb, ho, rfl⟩ := hr
        have h1 := (hrel.heap.inMem e he).2
        have h2 := hrel.heap.memLt
        unfold UInt256.size at h2
        have hst := steps_ptrCast P host I (rest := rest) (s := s) (w := w) (y := .ptr (e.addr + o)) hat hx hti
          (by rw [hk]; simp only [Value.ptr.injEq]; unfold wordMod; omega) hv
        exact key hc (by rw [hh]; exact ⟨e, he, hb, ho, rfl⟩) hst
      · have hst := steps_ptrCast P host I (rest := rest) (s := s) (w := w) hat hx hti (by rw [hk]) hv
        exact key hc (by rw [hh]; exact hr) hst
  · cases hok

end Sound

end Fe.Link2
