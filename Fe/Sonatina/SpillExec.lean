import Fe.Sonatina.Steps.Oracle
import Fe.Sonatina.Steps.SlotWrite

/-!
# `ExecSp`: the machine IR with arbitrary writes in a function's spill reserve and fixed slots

The instrumented machine IR (`Spill.lean`) stores each spilled value at its word between the
machine IR's statements, and runs each statement under a guard that panics if the statement changes
a word it protects.  What the stores write is arbitrary as far as the placement proof (`Place/`) is
concerned, so the proof is against a relation that allows it: `ExecSp E inh name args w r`, the run of
function `name` of `E.m` on `args` from world `w` ends in `r`, with the words `inh` its callers
protect.

- between any two statements of a function (and before the first, after the last), the memory may
  change in the function's reserve `E.Res f`, outside the protected words (`ExecSpBody.havoc`);
- the fixed slots `E.Slots f` (words below `64`, which the IR writes too: the stores of the word
  terminators) change only where the IR has no data in them (`SlotHavoc`, which also covers the
  reserve): at a block's start, after a statement while no statement of the block so far has
  written memory at an immediate address below `64` (the index `sl` of `ExecSpBody`), and before a
  terminator that reads no memory in a block with no such write;
- a statement that is no call leaves every byte of the protected words, of the reserve and, unless
  it writes at an immediate address below `64` (`Stmt.slotWrite`), of the fixed slots as it was, or
  the run ends in the panic `spillClobbered` (`step`, `clobber`, `KeptBy`);
- a call protects, besides `inh`, words `ws` of the reserve or fixed slots that the callee's
  footprint misses (`call`); the callee returns only if it leaves them as they were (`ExecSp.kept`).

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

theorem Havoc.trans {Rs : List (Nat × Nat)} {inh : List Nat} {w w₁ w₂ : World}
    (h₁ : Havoc Rs inh w w₁) (h₂ : Havoc Rs inh w₁ w₂) : Havoc Rs inh w w₂ := by
  refine ⟨?_, fun b hb => ?_⟩
  · have e₂ := h₂.1
    have e₁ := h₁.1
    rw [e₂, e₁]
  · by_cases h : byteAt w₂.memory b = byteAt w₁.memory b
    · exact h₁.2 b (h ▸ hb)
    · exact h₂.2 b h

theorem Havoc.refl (Rs : List (Nat × Nat)) (inh : List Nat) (w : World) : Havoc Rs inh w w :=
  ⟨rfl, fun _ hb => absurd rfl hb⟩

theorem Havoc.mono_ranges {Rs Rs' : List (Nat × Nat)} {inh : List Nat} {w w' : World}
    (hR : ∀ b, InRanges Rs b → InRanges Rs' b) (h : Havoc Rs inh w w') : Havoc Rs' inh w w' :=
  ⟨h.1, fun b hb => ⟨hR b (h.2 b hb).1, (h.2 b hb).2⟩⟩

/-- What the runs of `ExecSp` share: the module, its context and the execution environment, and per
    function name its spill reserve and its footprint (byte ranges) and its fixed spill slots (the
    words below `64` its spilled values are stored at). -/
structure SpEnv where
  m : Module
  c : Ctx
  I : ExecutionEnv
  Res : String → List (Nat × Nat)
  FP : String → List (Nat × Nat)
  Slots : String → List Nat

/-- The terminator reads no memory. -/
def Term.memFree : Term → Bool
  | .jump _ | .br .. | .brTable .. | .ret _ | .evmStop | .evmInvalid | .evmSelfDestruct _
  | .unreachable => true
  | .evmReturn .. | .evmRevert .. => false

/-- `w'` is `w` with some bytes of the reserve or of the fixed slots of `f` changed, none of a
    protected word: what a chain of spill stores writes where the instrumentation puts one (one
    havoc of both covers a chain that mixes reserve and slot words in any order). -/
abbrev SlotHavoc (E : SpEnv) (f : String) (inh : List Nat) (w w' : World) : Prop :=
  Havoc (E.Res f ++ slotRanges (E.Slots f)) inh w w'

/-- A havoc of the reserve is a slot havoc. -/
theorem Havoc.slot {E : SpEnv} {f : String} {inh : List Nat} {w w' : World}
    (h : Havoc (E.Res f) inh w w') : SlotHavoc E f inh w w' :=
  h.mono_ranges fun _ ⟨r, hr, h1, h2⟩ => ⟨r, List.mem_append_left _ hr, h1, h2⟩

/-- What a statement of `f` other than a call keeps: the protected words, the reserve, and the slot
    words unless it writes at an immediate address below `64`. -/
def KeptBy (E : SpEnv) (f : String) (inh : List Nat) (s : Stmt) : Nat → Prop := fun b =>
  InWords inh b ∨ InRanges (E.Res f) b ∨ (s.slotWrite = false ∧ InWords (E.Slots f) b)

/-- The block has no statement that writes memory at an immediate address below `64`, and its
    terminator reads no memory: a slot havoc may come before the terminator. -/
def Block.slotFree (b : Block) : Bool := !b.body.any Stmt.slotWrite && b.term.memFree

/-- How a call ends: the words its caller protects, the function, its arguments and the world
    it starts from, and its result.  `ExecSp E` is the call relation the runs of a module satisfy. -/
abbrev SpCallRel := List Nat → String → List Val → World → Except (Exit World) (List Val × World) → Prop

mutual

/-- The run of statements `ss` of function `f` from environment `env` and world `w`, ending in
    `out`, with the words `inh` its callers protect; its calls end as `Cl` says.  `sl`: no statement
    of the block before `ss` writes at an immediate address below `64`, so the fixed slots hold no
    data of the IR (a slot havoc may follow a statement only then). -/
inductive ExecSpBody (E : SpEnv) (Cl : SpCallRel) :
    String → List Nat → Bool → Env → List Stmt → World → Except (Exit World) (Env × World) → Prop
  | nil {f : String} {inh : List Nat} {sl : Bool} {env : Env} {w : World} :
      ExecSpBody E Cl f inh sl env [] w (.ok (env, w))
  | havoc {f : String} {inh : List Nat} {sl : Bool} {env : Env} {ss : List Stmt} {w w' : World}
      {out : Except (Exit World) (Env × World)}
      (hv : Havoc (E.Res f) inh w w') (h : ExecSpBody E Cl f inh sl env ss w' out) :
      ExecSpBody E Cl f inh sl env ss w out
  | step {f : String} {inh : List Nat} {sl : Bool} {env env' : Env} {s : Stmt} {ss : List Stmt}
      {w w' w'' : World} {vals : List Val} {out : Except (Exit World) (Env × World)}
      (hc : ∀ g args, s.inst ≠ .call g args)
      (hr : (runInst E.c env s.inst).exec E.I w = some (.ok (vals, w')))
      (hk : Kept (KeptBy E f inh s) w w')
      (hb : (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')))
      (hs : SlotHavoc E f inh w' w'') (hsl : (sl && !s.slotWrite) = false → w'' = w')
      (h : ExecSpBody E Cl f inh (sl && !s.slotWrite) env' ss w'' out) :
      ExecSpBody E Cl f inh sl env (s :: ss) w out
  | exit {f : String} {inh : List Nat} {sl : Bool} {env : Env} {s : Stmt} {ss : List Stmt}
      {w : World} {e : Exit World}
      (hc : ∀ g args, s.inst ≠ .call g args)
      (hr : (runInst E.c env s.inst).exec E.I w = some (.error e)) :
      ExecSpBody E Cl f inh sl env (s :: ss) w (.error e)
  | clobber {f : String} {inh : List Nat} {sl : Bool} {env : Env} {s : Stmt} {ss : List Stmt}
      {w w' : World} {vals : List Val}
      (hc : ∀ g args, s.inst ≠ .call g args)
      (hr : (runInst E.c env s.inst).exec E.I w = some (.ok (vals, w')))
      (hk : ¬ Kept (KeptBy E f inh s) w w') :
      ExecSpBody E Cl f inh sl env (s :: ss) w (.error (.panic spillClobbered))
  | call {f : String} {inh : List Nat} {sl : Bool} {env env' : Env} {s : Stmt} {ss : List Stmt}
      {w w' w'' : World} {g : String} {args : List Operand} {vs vals : List Val} {ws : List Nat}
      {out : Except (Exit World) (Env × World)}
      (hi : s.inst = .call g args)
      (ha : (args.mapM (evalOperand env)).exec E.I w = some (.ok (vs, w)))
      (hws : ∀ x ∈ ws, (∃ r ∈ E.Res f, r.1 ≤ x ∧ x + 32 ≤ r.2) ∨ x ∈ E.Slots f)
      (hdis : ∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1)
      (hg : Cl (inh ++ ws) g vs w (.ok (vals, w')))
      (hb : (bind env s.dsts vals).exec E.I w' = some (.ok (env', w')))
      (hs : SlotHavoc E f inh w' w'') (hsl : sl = false → w'' = w')
      (h : ExecSpBody E Cl f inh sl env' ss w'' out) : ExecSpBody E Cl f inh sl env (s :: ss) w out
  | callExit {f : String} {inh : List Nat} {sl : Bool} {env : Env} {s : Stmt} {ss : List Stmt}
      {w : World} {g : String} {args : List Operand} {vs : List Val} {ws : List Nat}
      {e : Exit World}
      (hi : s.inst = .call g args)
      (ha : (args.mapM (evalOperand env)).exec E.I w = some (.ok (vs, w)))
      (hws : ∀ x ∈ ws, (∃ r ∈ E.Res f, r.1 ≤ x ∧ x + 32 ≤ r.2) ∨ x ∈ E.Slots f)
      (hdis : ∀ x ∈ ws, ∀ r ∈ E.FP g, r.2 ≤ x ∨ x + 32 ≤ r.1)
      (hg : Cl (inh ++ ws) g vs w (.error e)) :
      ExecSpBody E Cl f inh sl env (s :: ss) w (.error e)

/-- The run of function `f`'s blocks from block `id`, entered from `prev`: each block's statements
    after a slot havoc at its start, its terminator after one where the block is `slotFree`. -/
inductive ExecSpBlocks (E : SpEnv) (Cl : SpCallRel) :
    Func → List Nat → Env → Option Nat → Nat → World → Except (Exit World) (List Val × World) → Prop
  | goto {f : Func} {inh : List Nat} {env env₁ env₂ : Env} {prev : Option Nat} {id dest : Nat}
      {w w₀ w₂ w₃ : World} {b : Block} {out : Except (Exit World) (List Val × World)}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hs₀ : SlotHavoc E f.name inh w w₀)
      (hbody : ExecSpBody E Cl f.name inh true env₁ b.body w₀ (.ok (env₂, w₂)))
      (hs₂ : SlotHavoc E f.name inh w₂ w₃) (hsf : b.slotFree = false → w₃ = w₂)
      (ht : (runTerm env₂ b.term).exec E.I w₃ = some (.ok (.goto env₂ dest, w₃)))
      (h : ExecSpBlocks E Cl f inh env₂ (some id) dest w₃ out) :
      ExecSpBlocks E Cl f inh env prev id w out
  | done {f : Func} {inh : List Nat} {env env₁ env₂ : Env} {prev : Option Nat} {id : Nat}
      {w w₀ w₂ w₃ : World} {b : Block} {vals : List Val}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hs₀ : SlotHavoc E f.name inh w w₀)
      (hbody : ExecSpBody E Cl f.name inh true env₁ b.body w₀ (.ok (env₂, w₂)))
      (hs₂ : SlotHavoc E f.name inh w₂ w₃) (hsf : b.slotFree = false → w₃ = w₂)
      (ht : (runTerm env₂ b.term).exec E.I w₃ = some (.ok (.done vals, w₃))) :
      ExecSpBlocks E Cl f inh env prev id w (.ok (vals, w₃))
  | termExit {f : Func} {inh : List Nat} {env env₁ env₂ : Env} {prev : Option Nat} {id : Nat}
      {w w₀ w₂ w₃ : World} {b : Block} {e : Exit World}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hs₀ : SlotHavoc E f.name inh w w₀)
      (hbody : ExecSpBody E Cl f.name inh true env₁ b.body w₀ (.ok (env₂, w₂)))
      (hs₂ : SlotHavoc E f.name inh w₂ w₃) (hsf : b.slotFree = false → w₃ = w₂)
      (ht : (runTerm env₂ b.term).exec E.I w₃ = some (.error e)) :
      ExecSpBlocks E Cl f inh env prev id w (.error e)
  | bodyExit {f : Func} {inh : List Nat} {env env₁ : Env} {prev : Option Nat} {id : Nat}
      {w w₀ : World} {b : Block} {e : Exit World}
      (hb : f.block? id = some b) (he : (enter env prev b).exec E.I w = some (.ok (env₁, w)))
      (hs₀ : SlotHavoc E f.name inh w w₀)
      (hbody : ExecSpBody E Cl f.name inh true env₁ b.body w₀ (.error e)) :
      ExecSpBlocks E Cl f inh env prev id w (.error e)

end

/-- A derivation after a havoc (of the reserve where no slot havoc may come) is one after a front
    slot havoc where one may come, which the statement before it or its block's start takes. -/
theorem ExecSpBody.front {E : SpEnv} {Cl : SpCallRel} {f : String} {inh : List Nat} {sl : Bool}
    {env : Env} {ss : List Stmt} {w wi : World} {out : Except (Exit World) (Env × World)}
    (hv : SlotHavoc E f inh w wi) (hvr : sl = false → Havoc (E.Res f) inh w wi)
    (D : ExecSpBody E Cl f inh sl env ss wi out) :
    ∃ w₀, SlotHavoc E f inh w w₀ ∧ (sl = false → w₀ = w) ∧
      ExecSpBody E Cl f inh sl env ss w₀ out := by
  cases sl
  · exact ⟨w, Havoc.refl _ _ _, fun _ => rfl, .havoc (hvr rfl) D⟩
  · exact ⟨wi, hv, (fun h => nomatch h), D⟩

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
    {f : String} {inh : List Nat} {sl : Bool} {env : Env} {ss : List Stmt} {w : World}
    {out : Except (Exit World) (Env × World)}
    (h : ExecSpBody E Cl f inh sl env ss w out) : ExecSpBody E Cl' f inh sl env ss w out :=
  match h with
  | .nil => .nil
  | .havoc hv h => .havoc hv (ExecSpBody.mono hCl h)
  | .step hc hr hk hb hs hsl h => .step hc hr hk hb hs hsl (ExecSpBody.mono hCl h)
  | .exit hc hr => .exit hc hr
  | .clobber hc hr hk => .clobber hc hr hk
  | .call hi ha hws hdis hg hb hs hsl h =>
    .call hi ha hws hdis (hCl _ _ _ _ _ hg) hb hs hsl (ExecSpBody.mono hCl h)
  | .callExit hi ha hws hdis hg => .callExit hi ha hws hdis (hCl _ _ _ _ _ hg)

theorem ExecSpBlocks.mono {E : SpEnv} {Cl Cl' : SpCallRel}
    (hCl : ∀ i g a w r, Cl i g a w r → Cl' i g a w r)
    {f : Func} {inh : List Nat} {env : Env} {prev : Option Nat} {id : Nat} {w : World}
    {out : Except (Exit World) (List Val × World)}
    (h : ExecSpBlocks E Cl f inh env prev id w out) : ExecSpBlocks E Cl' f inh env prev id w out :=
  match h with
  | .goto hb he hs₀ hbody hs₂ hsf ht h =>
    .goto hb he hs₀ (ExecSpBody.mono hCl hbody) hs₂ hsf ht (ExecSpBlocks.mono hCl h)
  | .done hb he hs₀ hbody hs₂ hsf ht => .done hb he hs₀ (ExecSpBody.mono hCl hbody) hs₂ hsf ht
  | .termExit hb he hs₀ hbody hs₂ hsf ht =>
    .termExit hb he hs₀ (ExecSpBody.mono hCl hbody) hs₂ hsf ht
  | .bodyExit hb he hs₀ hbody => .bodyExit hb he hs₀ (ExecSpBody.mono hCl hbody)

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
    {f : String} {inh : List Nat} {sl : Bool} {env : Env} {ss : List Stmt}
    {w : World} {out : Except (Exit World) (Env × World)}
    (h : ExecSpBody E Cl f inh sl env ss w out) :
    ∀ env' w', out = .ok (env', w') → Kept (InWords inh) w w' :=
  match h with
  | .nil => fun _ _ h => by cases h; exact Kept.refl _ _
  | .havoc hv h => fun _ _ ho => hv.kept.trans (ExecSpBody.kept hCl h _ _ ho)
  | .step _ _ hk _ hs _ h => fun _ _ ho =>
    ((hk.mono fun b hb => Or.inl hb).trans hs.kept).trans (ExecSpBody.kept hCl h _ _ ho)
  | .exit _ _ => fun _ _ h => by cases h
  | .clobber _ _ _ => fun _ _ h => by cases h
  | .call _ _ _ _ hg _ hs _ h => fun _ _ ho =>
    (((hCl _ _ _ _ _ _ hg).mono fun b ⟨x, hx, h1, h2⟩ =>
      ⟨x, List.mem_append_left _ hx, h1, h2⟩).trans hs.kept).trans (ExecSpBody.kept hCl h _ _ ho)
  | .callExit _ _ _ _ _ => fun _ _ h => by cases h

theorem ExecSpBlocks.kept {E : SpEnv} {Cl : SpCallRel}
    (hCl : ∀ inh g vs w vals w', Cl inh g vs w (.ok (vals, w')) → Kept (InWords inh) w w')
    {f : Func} {inh : List Nat} {env : Env} {prev : Option Nat}
    {id : Nat} {w : World} {out : Except (Exit World) (List Val × World)}
    (h : ExecSpBlocks E Cl f inh env prev id w out) :
    ∀ vals w', out = .ok (vals, w') → Kept (InWords inh) w w' :=
  match h with
  | .goto _ _ hs₀ hbody hs₂ _ _ h => fun _ _ ho =>
    ((hs₀.kept.trans (ExecSpBody.kept hCl hbody _ _ rfl)).trans hs₂.kept).trans
      (ExecSpBlocks.kept hCl h _ _ ho)
  | .done _ _ hs₀ hbody hs₂ _ _ => fun _ _ ho => by
    cases ho; exact (hs₀.kept.trans (ExecSpBody.kept hCl hbody _ _ rfl)).trans hs₂.kept
  | .termExit _ _ _ _ _ _ _ => fun _ _ h => by cases h
  | .bodyExit _ _ _ _ => fun _ _ h => by cases h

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
