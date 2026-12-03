import Fe.Sonatina.Steps.Oracle

/-!
# `ExecSp`: the machine IR with arbitrary writes in a function's spill reserve

The instrumented machine IR (`Spill.lean`) stores each spilled value at its word between the
machine IR's statements, and runs each statement under a guard that panics if the statement changes
a word it protects.  What the stores write is arbitrary as far as the placement proof (`Place/`) is
concerned, so the proof is against a relation that allows it: `ExecSp E inh name args w r`, the run of
function `name` of `E.m` on `args` from world `w` ends in `r`, with the words `inh` its callers
protect.

- between any two statements of a function (and before the first, after the last), the memory may
  change in the function's reserve `E.Res f`, outside the protected words (`ExecSpBody.havoc`);
- a statement that is no call leaves every byte of the protected words and of the reserve as it
  was, or the run ends in the panic `spillClobbered` (`step`, `clobber`);
- a call protects, besides `inh`, words `ws` of the reserve that the callee's footprint misses
  (`call`); the callee returns only if it leaves them as they were (`ExecSp.kept`).

`ExecSp.ret` asks nothing of the world at the return: every `ok` run of a function leaves the words
it was asked to protect as they were (`ExecSp.kept`), so that a returning derivation needs no premise
and the instrumented run's panic at a return is a panic of an earlier statement.

The link to the instrumented run is `SpillBridge.lean`; to the lowering's machine IR,
`Steps/SpillSteps.lean`; to H, `Stage3/Place/SpillSim.lean`.
-/

namespace Fe.Sonatina

open Ethereum Fe Fe.EVM Fe.Sonatina.Steps

/-- The memory's byte at `b`, zero past its end. -/
def byteAt (m : ByteArray) (b : Nat) : UInt8 := m.data.getD b 0

/-- The byte lies in one of the ranges `[lo, hi)`. -/
def InRanges (rs : List (Nat × Nat)) (b : Nat) : Prop := ∃ r ∈ rs, r.1 ≤ b ∧ b < r.2

/-- The byte lies in one of the 32-byte words at the addresses. -/
def InWords (ws : List Nat) (b : Nat) : Prop := ∃ w ∈ ws, w ≤ b ∧ b < w + 32

/-- `w'` is `w` with some bytes of its memory changed, all of them in `Rs` and none in a word of
    `inh`. -/
def Havoc (Rs : List (Nat × Nat)) (inh : List Nat) (w w' : World) : Prop :=
  w' = { w with memory := w'.memory } ∧
    ∀ b, byteAt w'.memory b ≠ byteAt w.memory b → InRanges Rs b ∧ ¬ InWords inh b

/-- Every byte of `P` is as it was. -/
def Kept (P : Nat → Prop) (w w' : World) : Prop := ∀ b, P b → byteAt w'.memory b = byteAt w.memory b

theorem Kept.refl (P : Nat → Prop) (w : World) : Kept P w w := fun _ _ => rfl

theorem Kept.trans {P : Nat → Prop} {w₁ w₂ w₃ : World} (h₁ : Kept P w₁ w₂) (h₂ : Kept P w₂ w₃) :
    Kept P w₁ w₃ := fun b hb => (h₂ b hb).trans (h₁ b hb)

theorem Kept.mono {P Q : Nat → Prop} {w w' : World} (h : Kept Q w w') (hPQ : ∀ b, P b → Q b) :
    Kept P w w' := fun b hb => h b (hPQ b hb)

theorem Havoc.kept {Rs : List (Nat × Nat)} {inh : List Nat} {w w' : World} (h : Havoc Rs inh w w') :
    Kept (InWords inh) w w' := fun b hb => by
  by_contra hne
  exact (h.2 b hne).2 hb

/-- What the runs of `ExecSp` share: the module, its context and the execution environment, and per
    function name its spill reserve and its footprint (byte ranges). -/
structure SpEnv where
  m : Module
  c : Ctx
  I : ExecutionEnv
  Res : String → List (Nat × Nat)
  FP : String → List (Nat × Nat)

/-- How a call ends: the words its caller protects, the function, its arguments and the world
    it starts from, and its result.  `ExecSp E` is the call relation the runs of a module satisfy. -/
abbrev SpCallRel := List Nat → String → List Val → World → Except (Exit World) (List Val × World) → Prop

mutual

/-- The run of statements `ss` of function `f` from environment `env` and world `w`, ending in
    `out`, with the words `inh` its callers protect; its calls end as `Cl` says. -/
inductive ExecSpBody (E : SpEnv) (Cl : SpCallRel) :
    String → List Nat → Env → List Stmt → World → Except (Exit World) (Env × World) → Prop
  | nil {f : String} {inh : List Nat} {env : Env} {w : World} :
      ExecSpBody E Cl f inh env [] w (.ok (env, w))
  | havoc {f : String} {inh : List Nat} {env : Env} {ss : List Stmt} {w w' : World}
      {out : Except (Exit World) (Env × World)}
      (hv : Havoc (E.Res f) inh w w') (h : ExecSpBody E Cl f inh env ss w' out) :
      ExecSpBody E Cl f inh env ss w out
  | step {f : String} {inh : List Nat} {env env' : Env} {s : Stmt} {ss : List Stmt} {w w' : World}
      {vals : List Val} {out : Except (Exit World) (Env × World)}
      (hc : ∀ g args, s.inst ≠ .call g args)
      (hr : (runInst E.c env s.inst).exec E.I w = some (.ok (vals, w')))
      (hk : Kept (fun b => InWords inh b ∨ InRanges (E.Res f) b) w w')
      (hb : (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')))
      (h : ExecSpBody E Cl f inh env' ss w' out) : ExecSpBody E Cl f inh env (s :: ss) w out
  | exit {f : String} {inh : List Nat} {env : Env} {s : Stmt} {ss : List Stmt} {w : World}
      {e : Exit World}
      (hc : ∀ g args, s.inst ≠ .call g args)
      (hr : (runInst E.c env s.inst).exec E.I w = some (.error e)) :
      ExecSpBody E Cl f inh env (s :: ss) w (.error e)
  | clobber {f : String} {inh : List Nat} {env : Env} {s : Stmt} {ss : List Stmt} {w w' : World}
      {vals : List Val}
      (hc : ∀ g args, s.inst ≠ .call g args)
      (hr : (runInst E.c env s.inst).exec E.I w = some (.ok (vals, w')))
      (hk : ¬ Kept (fun b => InWords inh b ∨ InRanges (E.Res f) b) w w') :
      ExecSpBody E Cl f inh env (s :: ss) w (.error (.panic spillClobbered))
  | call {f : String} {inh : List Nat} {env env' : Env} {s : Stmt} {ss : List Stmt} {w w' : World}
      {g : String} {args : List Operand} {vs vals : List Val} {ws : List Nat}
      {out : Except (Exit World) (Env × World)}
      (hi : s.inst = .call g args)
      (ha : (args.mapM (evalOperand env)).exec E.I w = some (.ok (vs, w)))
      (hws : ∀ x ∈ ws, ∃ r ∈ E.Res f, r.1 ≤ x ∧ x + 32 ≤ r.2)
      (hdis : ∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1)
      (hg : Cl (inh ++ ws) g vs w (.ok (vals, w')))
      (hb : (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')))
      (h : ExecSpBody E Cl f inh env' ss w' out) : ExecSpBody E Cl f inh env (s :: ss) w out
  | callExit {f : String} {inh : List Nat} {env : Env} {s : Stmt} {ss : List Stmt} {w : World}
      {g : String} {args : List Operand} {vs : List Val} {ws : List Nat} {e : Exit World}
      (hi : s.inst = .call g args)
      (ha : (args.mapM (evalOperand env)).exec E.I w = some (.ok (vs, w)))
      (hws : ∀ x ∈ ws, ∃ r ∈ E.Res f, r.1 ≤ x ∧ x + 32 ≤ r.2)
      (hdis : ∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1)
      (hg : Cl (inh ++ ws) g vs w (.error e)) :
      ExecSpBody E Cl f inh env (s :: ss) w (.error e)

/-- The run of function `f`'s blocks from block `id`, entered from `prev`. -/
inductive ExecSpBlocks (E : SpEnv) (Cl : SpCallRel) :
    Func → List Nat → Env → Option Nat → Nat → World → Except (Exit World) (List Val × World) → Prop
  | goto {f : Func} {inh : List Nat} {env env₁ env₂ : Env} {prev : Option Nat} {id dest : Nat}
      {w w₂ : World} {b : Block} {out : Except (Exit World) (List Val × World)}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hbody : ExecSpBody E Cl f.name inh env₁ b.body w (.ok (env₂, w₂)))
      (ht : (runTerm env₂ b.term).exec E.I w₂ = some (.ok (.goto env₂ dest, w₂)))
      (h : ExecSpBlocks E Cl f inh env₂ (some id) dest w₂ out) :
      ExecSpBlocks E Cl f inh env prev id w out
  | done {f : Func} {inh : List Nat} {env env₁ env₂ : Env} {prev : Option Nat} {id : Nat}
      {w w₂ : World} {b : Block} {vals : List Val}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hbody : ExecSpBody E Cl f.name inh env₁ b.body w (.ok (env₂, w₂)))
      (ht : (runTerm env₂ b.term).exec E.I w₂ = some (.ok (.done vals, w₂))) :
      ExecSpBlocks E Cl f inh env prev id w (.ok (vals, w₂))
  | termExit {f : Func} {inh : List Nat} {env env₁ env₂ : Env} {prev : Option Nat} {id : Nat}
      {w w₂ : World} {b : Block} {e : Exit World}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hbody : ExecSpBody E Cl f.name inh env₁ b.body w (.ok (env₂, w₂)))
      (ht : (runTerm env₂ b.term).exec E.I w₂ = some (.error e)) :
      ExecSpBlocks E Cl f inh env prev id w (.error e)
  | bodyExit {f : Func} {inh : List Nat} {env env₁ : Env} {prev : Option Nat} {id : Nat}
      {w : World} {b : Block} {e : Exit World}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hbody : ExecSpBody E Cl f.name inh env₁ b.body w (.error e)) :
      ExecSpBlocks E Cl f inh env prev id w (.error e)

end

/-- The run of function `name` of `E.m` on `args` with the words `inh` protected, its calls ending as
    `Cl` says. -/
def SpRun (E : SpEnv) (Cl : SpCallRel) : SpCallRel := fun inh name args w r =>
  ∃ f entry env, E.m.func? name = some f ∧ f.blocks.head? = some entry ∧
    (bind {} f.params args).exec E.I w = some (.ok (env, w)) ∧
    ExecSpBlocks E Cl f inh env none entry.id w r

/-- The run of function `name` on `args` with the words `inh` protected: the least call relation
    closed under `SpRun`. -/
def ExecSp (E : SpEnv) : SpCallRel := fun inh name args w r =>
  ∀ Cl : SpCallRel, (∀ inh name args w r, SpRun E Cl inh name args w r → Cl inh name args w r) →
    Cl inh name args w r

mutual

theorem ExecSpBody.mono {E : SpEnv} {Cl Cl' : SpCallRel} (hCl : ∀ i g a w r, Cl i g a w r → Cl' i g a w r)
    {f : String} {inh : List Nat} {env : Env} {ss : List Stmt} {w : World}
    {out : Except (Exit World) (Env × World)}
    (h : ExecSpBody E Cl f inh env ss w out) : ExecSpBody E Cl' f inh env ss w out :=
  match h with
  | .nil => .nil
  | .havoc hv h => .havoc hv (ExecSpBody.mono hCl h)
  | .step hc hr hk hb h => .step hc hr hk hb (ExecSpBody.mono hCl h)
  | .exit hc hr => .exit hc hr
  | .clobber hc hr hk => .clobber hc hr hk
  | .call hi ha hws hdis hg hb h => .call hi ha hws hdis (hCl _ _ _ _ _ hg) hb (ExecSpBody.mono hCl h)
  | .callExit hi ha hws hdis hg => .callExit hi ha hws hdis (hCl _ _ _ _ _ hg)

theorem ExecSpBlocks.mono {E : SpEnv} {Cl Cl' : SpCallRel}
    (hCl : ∀ i g a w r, Cl i g a w r → Cl' i g a w r)
    {f : Func} {inh : List Nat} {env : Env} {prev : Option Nat} {id : Nat} {w : World}
    {out : Except (Exit World) (List Val × World)}
    (h : ExecSpBlocks E Cl f inh env prev id w out) : ExecSpBlocks E Cl' f inh env prev id w out :=
  match h with
  | .goto hb he hbody ht h => .goto hb he (ExecSpBody.mono hCl hbody) ht (ExecSpBlocks.mono hCl h)
  | .done hb he hbody ht => .done hb he (ExecSpBody.mono hCl hbody) ht
  | .termExit hb he hbody ht => .termExit hb he (ExecSpBody.mono hCl hbody) ht
  | .bodyExit hb he hbody => .bodyExit hb he (ExecSpBody.mono hCl hbody)

end

theorem SpRun.mono {E : SpEnv} {Cl Cl' : SpCallRel} (hCl : ∀ i g a w r, Cl i g a w r → Cl' i g a w r)
    {inh : List Nat} {name : String} {args : List Val} {w : World}
    {r : Except (Exit World) (List Val × World)} (h : SpRun E Cl inh name args w r) :
    SpRun E Cl' inh name args w r :=
  let ⟨f, entry, env, hf, he, hp, hr⟩ := h
  ⟨f, entry, env, hf, he, hp, ExecSpBlocks.mono hCl hr⟩

/-- A run of a function, its calls runs of `ExecSp`, is a run of `ExecSp`. -/
theorem ExecSp.run {E : SpEnv} {inh : List Nat} {name : String} {args : List Val} {w : World}
    {r : Except (Exit World) (List Val × World)} (h : SpRun E (ExecSp E) inh name args w r) :
    ExecSp E inh name args w r :=
  fun Cl hCl => hCl _ _ _ _ _ (SpRun.mono (fun _ _ _ _ _ hg => hg Cl hCl) h)

/-- Induction on `ExecSp`: a call relation closed under `SpRun` holds of every run. -/
theorem ExecSp.induction {E : SpEnv} {P : SpCallRel}
    (hP : ∀ inh name args w r, SpRun E P inh name args w r → P inh name args w r)
    {inh : List Nat} {name : String} {args : List Val} {w : World}
    {r : Except (Exit World) (List Val × World)} (h : ExecSp E inh name args w r) :
    P inh name args w r := h P hP

/-- A run of `ExecSp` is a run of a function whose calls are runs of `ExecSp`. -/
theorem ExecSp.unfold {E : SpEnv} {inh : List Nat} {name : String} {args : List Val} {w : World}
    {r : Except (Exit World) (List Val × World)} (h : ExecSp E inh name args w r) :
    SpRun E (ExecSp E) inh name args w r :=
  h (SpRun E (ExecSp E)) fun _ _ _ _ _ hr => SpRun.mono (fun _ _ _ _ _ hg => ExecSp.run hg) hr

/-! ## What a returning run keeps -/

mutual

theorem ExecSpBody.kept {E : SpEnv} {Cl : SpCallRel}
    (hCl : ∀ inh g vs w vals w', Cl inh g vs w (.ok (vals, w')) → Kept (InWords inh) w w')
    {f : String} {inh : List Nat} {env : Env} {ss : List Stmt}
    {w : World} {out : Except (Exit World) (Env × World)}
    (h : ExecSpBody E Cl f inh env ss w out) :
    ∀ env' w', out = .ok (env', w') → Kept (InWords inh) w w' :=
  match h with
  | .nil => fun _ _ h => by cases h; exact Kept.refl _ _
  | .havoc hv h => fun _ _ ho => hv.kept.trans (ExecSpBody.kept hCl h _ _ ho)
  | .step _ _ hk _ h => fun _ _ ho =>
    (hk.mono fun b hb => Or.inl hb).trans (ExecSpBody.kept hCl h _ _ ho)
  | .exit _ _ => fun _ _ h => by cases h
  | .clobber _ _ _ => fun _ _ h => by cases h
  | .call _ _ _ _ hg _ h => fun _ _ ho =>
    ((hCl _ _ _ _ _ _ hg).mono fun b ⟨x, hx, h1, h2⟩ =>
      ⟨x, List.mem_append_left _ hx, h1, h2⟩).trans (ExecSpBody.kept hCl h _ _ ho)
  | .callExit _ _ _ _ _ => fun _ _ h => by cases h

theorem ExecSpBlocks.kept {E : SpEnv} {Cl : SpCallRel}
    (hCl : ∀ inh g vs w vals w', Cl inh g vs w (.ok (vals, w')) → Kept (InWords inh) w w')
    {f : Func} {inh : List Nat} {env : Env} {prev : Option Nat}
    {id : Nat} {w : World} {out : Except (Exit World) (List Val × World)}
    (h : ExecSpBlocks E Cl f inh env prev id w out) :
    ∀ vals w', out = .ok (vals, w') → Kept (InWords inh) w w' :=
  match h with
  | .goto _ _ hbody _ h => fun _ _ ho =>
    (ExecSpBody.kept hCl hbody _ _ rfl).trans (ExecSpBlocks.kept hCl h _ _ ho)
  | .done _ _ hbody _ => fun _ _ ho => by cases ho; exact ExecSpBody.kept hCl hbody _ _ rfl
  | .termExit _ _ _ _ => fun _ _ h => by cases h
  | .bodyExit _ _ _ => fun _ _ h => by cases h

end

theorem ExecSp.kept {E : SpEnv} {inh : List Nat} {name : String} {args : List Val}
    {w : World} {out : Except (Exit World) (List Val × World)}
    (h : ExecSp E inh name args w out) :
    ∀ vals w', out = .ok (vals, w') → Kept (InWords inh) w w' := by
  have := ExecSp.induction (E := E)
    (P := fun inh _ _ w r => ∀ vals w', r = .ok (vals, w') → Kept (InWords inh) w w')
    (fun inh name args w r ⟨f, entry, env, hf, he, hp, hr⟩ =>
      ExecSpBlocks.kept (fun inh g vs w vals w' hg => hg vals w' rfl) hr) h
  exact this

end Fe.Sonatina
