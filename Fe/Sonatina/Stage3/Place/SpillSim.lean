import Fe.Sonatina.Stage3.Place.SpillDia
import Fe.Sonatina.Stage3.Place.SpillCall

/-!
# Slice 1 against `ExecSp` (S-3)

Every run of the lowered machine module that `ExecSp` allows, from the entry free-pointer store, is
matched by a run of H (`callPSp_execSp`).  It is the only simulation of the lowered module: a plain
run is an `ExecSp` run with no reserve (`Sound.lean`).  The machine side is a derivation:

- A function's blocks (`blocks_sim_sp`): strong induction on the number of further blocks of the
  run (`SzB`), so that a diamond's template, which spans the blocks it skips over, reaches the
  continuation after the join.  Inside a block the walk (`walk_sim_sp`) goes statement by statement
  over the source's, matching the machine's `BTail`.
- A statement that is no call or diamond: the havocs move to the ends of its template
  (`btail_sandwich`) and the template runs exactly, at a world the invariant holds of (`inv_havoc`).
  The statement is the one of `TemplOk`; a step that changes the reserve or a protected word is
  one H ends in `ub` (`StepOk`'s `WriteLocalB`).
- A call: the callee's run is `ExecSp`'s, by induction on `ExecSp` (`func_sim_sp`): it gets the live
  blocks that miss its footprint (`gCall`), and the caller gets back those it had that are still
  live (`gRet`).
- A terminal fixed buffer (rule S6): the rest of the function after the site (`FixKSp`, `Fix.lean`).
- The free pointer is fresh (rule E) where the function started with it at the heap floor and
  nothing has bumped it since: a havoc keeps it (every reserve is at or above `0x60`), and so does a
  call to a function of the summary (`CallPSp`'s `retsFresh`).
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

theorem Module.func_name {m : Module} {name : String} {f : Func} (h : m.func? name = some f) :
    f.name = name := by
  unfold Module.func? at h
  simpa using List.find?_some h

/-! ## The obligations of a function -/

section obl

variable (P : HSection) (S : SecFacts) (Dr : Derived) (Q : Fn → HBlock → Nat → HEnv → Prop)
  (E : SpEnv)

/-- A statement whose template is statements of its block, no call and no diamond, in the shape
    `sandwich` takes: run from any world the invariant holds of (with the free pointer at the heap
    floor where it is fresh, in the function with the exact-base mallocs), they end as H's step
    does. -/
def StdKSp (fn : Fn) (b : HBlock) (i : Nat) (s : HStmt) (mb : Nat) (ms : List Stmt) (mb' : Nat)
    (ms' : List Stmt) : Prop :=
  (∀ callee args, s.inst ≠ .base (.call callee args)) ∧
  (fn.F.bumpsStmt s = true → S.hasHeap = true) ∧
  ∀ g hst w envH envM, Inv S hst w g → EnvRel S.z fn.F g hst envH envM (fn.live b i) →
    (fn.exactFn → fn.fp b i = true → fpWord w.memory = S.e) →
    ∃ pre, ms = pre ++ ms' ∧ mb' = mb ∧ TemplShape S.hasHeap E.c E.I pre ∧
      TemplOk P E.I E.c S fn.F g hst w envH envM s (fn.live b (i + 1)) pre

/-- A statement whose template branches (the dynamic `evm_mload_bytes`, the heap base clamp). -/
def DiaKSp (fn : Fn) (b : HBlock) (i : Nat) (s : HStmt) (mb : Nat) (ms : List Stmt) (mb' : Nat)
    (ms' : List Stmt) : Prop :=
  (∀ callee args, s.inst ≠ .base (.call callee args)) ∧
  (fn.F.bumpsStmt s = true → S.hasHeap = true) ∧
  ∃ mblk cv t₁ t₂ jb pre₂, fn.c.mf.block? mb = some mblk ∧ mblk.term = .br cv t₁ t₂ ∧
    fn.c.mf.block? mb' = some jb ∧ jb.body = pre₂ ++ ms' ∧
    (∀ a, (a = t₁ ∨ a = t₂) → a ≠ mb' →
      ∃ ab, fn.c.mf.block? a = some ab ∧ ab.phis = [] ∧ ab.term = .jump mb') ∧
    DiaShape S.hasHeap E.c E.I fn.c.mf ms t₁ t₂ mb' pre₂ ∧
    ∀ g hst w envH envM, Inv S hst w g → EnvRel S.z fn.F g hst envH envM (fn.live b i) →
      ∀ r, (diaRun E.c Ostuck fn.c.mf mb ms cv t₁ t₂ mb' jb pre₂ envM).exec E.I w = some r →
        StepOk P E.I S fn.F g hst w envH s (fn.live b (i + 1)) r

/-- A call. -/
def CallKSp (fns : Nat → Option Fn) (fn : Fn) (b : HBlock) (i : Nat) (s : HStmt) (mb : Nat)
    (ms : List Stmt) (mb' : Nat) (ms' : List Stmt) : Prop :=
  ∃ gn args ds' args', s.inst = .base (.call gn args) ∧ ms = ⟨ds', .call gn args'⟩ :: ms' ∧
    mb' = mb ∧
    ∀ (inh : List Nat) (g : Ghost) (hst : H.State) (w : World) (envH : HEnv) (envM : Env)
      (vs : List Val) (ws : List Nat),
      Inv S hst w g → ProtOk S E fn.F.fpf fn.c.mf.name inh g hst →
      EnvRel S.z fn.F g hst envH envM (fn.live b i) →
      (args'.mapM (evalOperand envM)).exec E.I w = some (.ok (vs, w)) →
      (∀ x ∈ ws, (∃ r ∈ E.Res fn.c.mf.name, r.1 ≤ x ∧ x + 32 ≤ r.2) ∨ x ∈ E.Slots fn.c.mf.name) →
      (∀ x ∈ ws, ∀ r ∈ E.FP gn, r.2 ≤ x ∨ x + 32 ≤ r.1) →
      (∀ e, CallPSp P E S Dr fns (inh ++ ws) gn vs w (.error e) →
        CallOk P E.I S fn.F g hst w envH s (fn.live b (i + 1)) (.error e)) ∧
      (∀ vals w' env', CallPSp P E S Dr fns (inh ++ ws) gn vs w (.ok (vals, w')) →
        (bind envM ds' vals).exec E.I w' = some (.ok (env', w')) →
        CallOk P E.I S fn.F g hst w envH s (fn.live b (i + 1)) (.ok (env', w')))

/-- A terminal fixed buffer (rule S6): every run of the rest of the function from the site that
    `ExecSp` allows is matched by H's run of the rest.  The site's H environment satisfies the
    invariant `Q` of H's runs of the function. -/
def FixKSp (fns : Nat → Option Fn) (fn : Fn) (b : HBlock) (i mb : Nat) (ms : List Stmt) : Prop :=
  ∀ inh g₀ hst₀ fe g hst w envH envM n, Inv S hst w g →
    ProtOk S E fn.F.fpf fn.c.mf.name inh g hst →
    EnvRel S.z fn.F g hst envH envM (fn.live b i) → Q fn b i envH →
    ∀ mblk, fn.c.mf.block? mb = some mblk →
    ∀ sl r, BTail E (CallPSp P E S Dr fns) fn.c.mf inh sl mb mblk ms envM w r n →
      Tail P E.I S Dr fn g₀ hst₀ fe b (b.body.drop i) envH hst r

/-- Every statement of every block, where the walk reaches it, is one of the four kinds. -/
def StmtOblSp (fns : Nat → Option Fn) (fn : Fn) : Prop :=
  ∀ b ∈ fn.f.blocks, ∀ i s, b.body[i]? = some s → ∀ mb ms cs, fn.pos b i = some (mb, ms, cs) →
    ∀ vm' mb' ms' ds, stmt fn.c true fn.F.vm s mb ms (calleeOf s cs).1 = some (vm', mb', ms', ds) →
      StdKSp P S E fn b i s mb ms mb' ms' ∨ DiaKSp P S E fn b i s mb ms mb' ms' ∨
      CallKSp P S Dr E fns fn b i s mb ms mb' ms' ∨ FixKSp P S Dr Q E fns fn b i mb ms

end obl

/-- H's outcome that excuses a machine stop excuses the stop at a world that agrees with it below `0x60`: the data
    and the world but for memory are the same, and `EndsAs` asks nothing of memory. -/
theorem excuses_stop_lowEq {o : Outcome} {d : ByteArray} {W w' : World} {α : Type}
    (h : Excuses o (.error (.stop d W) : Except (Exit World) α)) (hl : LowEqT W w') :
    Excuses o (.error (.stop d w') : Except (Exit World) α) := by
  have ha : w'.accounts = W.accounts := by have := congrArg World.accounts hl.1; exact this
  have hlg : w'.logs = W.logs := by have := congrArg World.logs hl.1; exact this
  have hc : w'.calls = W.calls := by have := congrArg World.calls hl.1; exact this
  rcases h with h | h | ⟨e, he, hm⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · cases he
    rcases hm with h | h | ⟨r', rfl, hend⟩
    · exact Or.inr (Or.inr ⟨_, rfl, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨_, rfl, Or.inr (Or.inl h)⟩)
    · refine Or.inr (Or.inr ⟨_, rfl, Or.inr (Or.inr ⟨r', rfl, ?_⟩)⟩)
      cases hend with
      | stop_stop hA hL hC => exact EndsAs.stop_stop (hA.trans ha.symm) (hL.trans hlg.symm) (hC.trans hc.symm)
      | exit => exact EndsAs.stop_stop ha.symm hlg.symm hc.symm
      | ok_stop hA hL hC => exact EndsAs.ok_stop (hA.trans ha.symm) (hL.trans hlg.symm) (hC.trans hc.symm)

/-- The terminator after the stores, run in the world `w'` the havocs left, ends as it does in the world `W` the
    stores alone left (`LowEqT`): what H's outcome excuses of the one it excuses of the other.  The revert reads the
    memory below `0x40` only, the stop carries the world, which differs in memory only. -/
theorem lowTerm_excuses {t : Term} (ht : LowTerm t) {env : Env} {I : ExecutionEnv} {W w' : World}
    (h : LowEqT W w') {e : Exit World} (hx : (runTerm env t).exec I w' = some (.error e)) :
    ∃ e₀, (runTerm env t).exec I W = some (.error e₀) ∧
      ∀ {o : Outcome} {α β : Type}, Excuses o (.error e₀ : Except (Exit World) α) →
        Excuses o (.error e : Except (Exit World) β) := by
  have hmem : ∀ n, n ≤ 0x40 → w'.memory.readWithPadding 0 n = W.memory.readWithPadding 0 n := fun n hn =>
    Check.readWithPadding_congr (fun i hi => h.2 (0 + i) (by omega))
  rcases ht with rfl | rfl | rfl
  · rw [exec_revert036] at hx
    cases hx
    refine ⟨_, exec_revert036 env I W, fun {o α β} hh => ?_⟩
    rw [← hmem 36 (by omega)] at hh
    exact Excuses.of_error hh
  · simp only [returnWordTerm] at hx ⊢
    rw [exec_return032] at hx
    cases hx
    refine ⟨_, exec_return032 env I W, fun {o α β} hh => ?_⟩
    rw [← hmem 32 (by omega)] at hh
    exact Excuses.of_error (excuses_stop_lowEq hh h)
  · simp only [revertBareWordTerm] at hx ⊢
    rw [exec_revert032] at hx
    cases hx
    refine ⟨_, exec_revert032 env I W, fun {o α β} hh => ?_⟩
    rw [← hmem 32 (by omega)] at hh
    exact Excuses.of_error hh

/-- A havoc of no range changes no byte. -/
theorem Havoc.nil_byteAt {Rs : List (Nat × Nat)} {inh : List Nat} {w w' : World} (hR : Rs = [])
    (h : Havoc Rs inh w w') (b : Nat) : byteAt w'.memory b = byteAt w.memory b := by
  by_contra hne
  obtain ⟨⟨r, hr, -⟩, -⟩ := h.2 b hne
  rw [hR] at hr
  cases hr

/-- The run of `evm_return a l`: it stops with the `l` bytes of memory at `a`, or it is stuck. -/
theorem exec_evmReturn (env : Env) (a l : Operand) :
    (∃ x y : UInt256, ∀ I w, (runTerm env (.evmReturn a l)).exec I w =
      some (.error (.stop (w.memory.readWithPadding x.toNat y.toNat) w))) ∨
    ∀ I w, (runTerm env (.evmReturn a l)).exec I w = none := by
  rcases evalWord_cases env a with ⟨x, hx⟩ | hx
  · rcases evalWord_cases env l with ⟨y, hy⟩ | hy
    · exact Or.inl ⟨x, y, fun I w => by simp [runTerm, hx, hy, returnData, Fe.M.stop]⟩
    · exact Or.inr fun I w => by simp [runTerm, hx, hy, stuck]
  · exact Or.inr fun I w => by simp [runTerm, hx, stuck]

/-- `evm_return` at a world whose memory has the same bytes as `W`'s: what H's outcome excuses of
    the one, it excuses of the other (the data are the same bytes, the worlds differ in memory). -/
theorem evmReturn_excuses {a l : Operand} {env : Env} {I : ExecutionEnv} {W w' : World}
    (h : LowEqT W w') (hb : ∀ b, byteAt w'.memory b = byteAt W.memory b) {e : Exit World}
    (hx : (runTerm env (.evmReturn a l)).exec I w' = some (.error e)) :
    ∃ e₀, (runTerm env (.evmReturn a l)).exec I W = some (.error e₀) ∧
      ∀ {o : Outcome} {α β : Type}, Excuses o (.error e₀ : Except (Exit World) α) →
        Excuses o (.error e : Except (Exit World) β) := by
  rcases exec_evmReturn env a l with ⟨x, y, hr⟩ | hr
  · rw [hr] at hx
    cases hx
    refine ⟨_, hr I W, fun {o α β} hh => ?_⟩
    have hd : w'.memory.readWithPadding x.toNat y.toNat = W.memory.readWithPadding x.toNat y.toNat :=
      Check.readWithPadding_congr fun i _ => hb (x.toNat + i)
    rw [hd]
    exact Excuses.of_error (excuses_stop_lowEq hh h)
  · rw [hr] at hx
    cases hx

/-- `evm_return` never goes on. -/
theorem evmReturn_not_ok {a l : Operand} {env : Env} {I : ExecutionEnv} {w : World}
    {x : Next × World} : (runTerm env (.evmReturn a l)).exec I w ≠ some (.ok x) := by
  rcases exec_evmReturn env a l with ⟨_, _, hr⟩ | hr <;> rw [hr] <;> simp

/-- What the simulation fixes about one source function. -/
structure FnOkSp (P : HSection) (S : SecFacts) (Dr : Derived) (Q : Fn → HBlock → Nat → HEnv → Prop)
    (low : Module) (E : SpEnv) (fns : Nat → Option Fn) (fn : Fn) : Prop where
  hname : low.func? fn.f.name = some fn.c.mf
  hsrc : P.module.func? fn.f.name = some fn.f
  blk : ∀ b ∈ fn.f.blocks, fn.f.block? b.id = some b
  walks : ∀ b ∈ fn.f.blocks, (fn.pos b b.body.length).isSome
  entry : EntryObl P E.I S fn
  phi : PhiObl P E.I S fn
  stmt : StmtOblSp P S Dr Q E fns fn
  term : TermObl E.I E.c S Dr fn
  /-- What follows a block's statements: nothing; the stores of `evm_revert_word` and of the word
      terminals (which miss the protected words: `stores`); or, in a section without a reserve or
      a fixed slot,
      `evm_return_code`'s `codecopy` and its return (the `codecopy` to `0` would meet a reserve, a
      slot or a caller's protected word). -/
  tshape : ∀ b ∈ fn.f.blocks, ∀ mb ms cs, fn.pos b b.body.length = some (mb, ms, cs) →
    ∀ mblk, fn.c.mf.block? mb = some mblk →
      ms = [] ∨ ((∀ s ∈ ms, LowStmt S.hasHeap s) ∧ LowTerm mblk.term) ∨
      ((∀ n, E.Res n = [] ∧ E.Slots n = []) ∧ ∃ o l, ms = [⟨[], .evm .codeCopy [imm 0, o, l]⟩] ∧
        mblk.term = .evmReturn (imm 0) l)
  qEntry : ∀ e, fn.f.blocks.head? = some e → ∀ vs envH,
    bindVals P.module.structs {} fn.f.params vs = some envH →
    ∀ envH₁, H.enter P.module.structs envH none e = some envH₁ → Q fn e 0 envH₁
  qStep : ∀ b ∈ fn.f.blocks, ∀ i s, b.body[i]? = some s → ∀ envH hst envH' hst', Q fn b i envH →
    ExecBody P E.I envH [s] hst (.cont envH' hst') → Q fn b (i + 1) envH'
  qEdge : ∀ b ∈ fn.f.blocks, ∀ envH hst d, Q fn b b.body.length envH →
    stepTerm E.I envH hst b.term = .goto d → ∀ db ∈ fn.f.blocks, db.id = d →
    ∀ envH₁, H.enter P.module.structs envH (some b.id) db = some envH₁ → Q fn db 0 envH₁
  stores : StoresOk E fn
  hRs : ResOk S (E.Res fn.c.mf.name) (E.Slots fn.c.mf.name)
  hRfp : ∀ r ∈ E.Res fn.c.mf.name, r ∈ fn.F.fpf
  hSfp : ∀ x ∈ E.Slots fn.c.mf.name, (x, x + 32) ∈ fn.F.fpf
  hRn : ∀ s rr, fn.F.R.find? s = some rr → rr ∈ fn.F.fpf ∧ ∀ r ∈ E.Res fn.c.mf.name, Disj r rr
  /-- No range of a site meets a fixed slot. -/
  hSn : ∀ s rr, fn.F.R.find? s = some rr → ∀ x ∈ E.Slots fn.c.mf.name, Disj (x, x + 32) rr
  /-- The frame's bump flags are the record's (rule E). -/
  bumpsEq : ∀ x, fn.F.bumps x = fn.c.frec.bumps x
  /-- A fresh block needs a heap. -/
  freshHeap : (∃ id, fn.startFresh id = true) → S.hasHeap = true
  /-- A block that starts fresh is entered from blocks that end fresh. -/
  freshEdge : ∀ b ∈ fn.f.blocks, ∀ c ∈ b.term.succs, fn.startFresh c = true →
    fn.fp b b.body.length = true

/-- A function whose free pointer is fresh somewhere is in a section with a heap. -/
theorem FnOkSp.fpHeap {P : HSection} {S : SecFacts} {Dr : Derived}
    {Q : Fn → HBlock → Nat → HEnv → Prop} {low : Module} {E : SpEnv} {fns : Nat → Option Fn}
    {fn : Fn} (hfn : FnOkSp P S Dr Q low E fns fn)
    {b : HBlock} {j : Nat} (h : fn.fp b j = true) : S.hasHeap = true :=
  hfn.freshHeap ⟨b.id, by simp only [Fn.fp, fpFresh, Bool.and_eq_true] at h; exact h.1⟩

/-! ## The simulation -/

section sim

variable {P : HSection} {S : SecFacts} {Dr : Derived} {Q : Fn → HBlock → Nat → HEnv → Prop}
  {E : SpEnv} {fns : Nat → Option Fn}

/-- What the induction on blocks says of a block run (for the start of a source block's region):
    from related states, the free pointer at `fe` if the block starts fresh, it is matched by H's
    run of the source block. -/
def RS (P : HSection) (S : SecFacts) (Dr : Derived) (Q : Fn → HBlock → Nat → HEnv → Prop)
    (E : SpEnv) (fn : Fn) (fe : Nat) (inh : List Nat) (env : Env) (prev : Option Nat) (id : Nat)
    (w : World) (r : Except (Exit World) (List Val × World)) : Prop :=
  ∀ b ∈ fn.f.blocks, ∀ mblk pH envH g g₀ hst hst₀, fn.start b = some (id, mblk) →
    PrevOk fn pH prev → EdgeRel S fn g hst pH b envH env → Inv S hst w g →
    ProtOk S E fn.F.fpf fn.c.mf.name inh g hst → GhostLe fn.F.fpf g₀ g hst₀ hst →
    (∀ b, g₀.live b → b < hst₀.blocks.size) →
    (∀ envH₁, H.enter P.module.structs envH pH b = some envH₁ → Q fn b 0 envH₁) →
    (fn.startFresh b.id = true → fpWord w.memory = fe) →
    ∃ fo, ExecBlocks P E.I fn.f envH pH b.id hst fo ∧ FRel S Dr fn g₀ hst₀ fe fo r

/-- The walk of a source block's statements, inside the induction on blocks: from the point before
    statement `i`, related, every machine run of the rest of the block and the blocks after it that
    `ExecSp` allows is matched by H's run of the rest of the source block. -/
theorem walk_sim_sp {low : Module} {fn : Fn} (hfn : FnOkSp P S Dr Q low E fns fn)
    (hFP : ∀ kg fg, fns kg = some fg → E.FP fg.f.name = fg.F.fpf) {fe : Nat}
    (hfe : fn.exactFn → fe = S.e) {inh : List Nat} {n : Nat}
    (hG : ∀ m, m < n → ∀ env prev id w r, SzB E (CallPSp P E S Dr fns) fn.c.mf inh env prev id w r m →
      RS P S Dr Q E fn fe inh env prev id w r)
    {b : HBlock} (hb : b ∈ fn.f.blocks) :
    ∀ k i, i + k = b.body.length → ∀ mb ms cs, fn.pos b i = some (mb, ms, cs) →
    ∀ mblk, fn.c.mf.block? mb = some mblk →
    ∀ g₀ hst₀ g hst w envH envM, Inv S hst w g →
      ProtOk S E fn.F.fpf fn.c.mf.name inh g hst →
      EnvRel S.z fn.F g hst envH envM (fn.live b i) → GhostLe fn.F.fpf g₀ g hst₀ hst →
      (∀ b, g₀.live b → b < hst₀.blocks.size) → Q fn b i envH →
      (fn.fp b i = true → fpWord w.memory = fe) →
      ∀ sl r, BTail E (CallPSp P E S Dr fns) fn.c.mf inh sl mb mblk ms envM w r n →
        Tail P E.I S Dr fn g₀ hst₀ fe b (b.body.drop i) envH hst r := by
  have hRs := hfn.hRs
  intro k
  induction k with
  | zero =>
    intro i hi mb ms cs hp mblk hmb g₀ hst₀ g hst w envH envM hI hP hE hgl hlt hQ hfr sl r hT
    simp only [Nat.add_zero] at hi
    subst hi
    obtain ⟨htb, hTerm⟩ := hfn.term b hb mb ms cs hp
    have hTerm' := hTerm mblk hmb Ostuck g hst
    rw [List.drop_length]
    have nil := ExecBody.nil (P := P) (I := E.I) (env := envH) (st := hst)
    rcases hfn.tshape b hb mb ms cs hp mblk hmb with hms0 | ⟨hlow, hrev⟩ |
      ⟨hnil, o, l, hms0, hret⟩
    · -- No statement before the terminator.
      subst hms0
      rcases hT with ⟨e, D, -⟩ | ⟨env₂, w₂, w₁, D, hs₂, -, hterm⟩
      · obtain ⟨w₁, hv₁, ho⟩ := ExecSpBody.nil_inv D
        cases ho
      obtain ⟨w₁', hv₁, ho⟩ := ExecSpBody.nil_inv D
      simp only [Except.ok.injEq, Prod.mk.injEq] at ho
      obtain ⟨henv, hw₂⟩ := ho
      rw [henv] at hterm
      rw [hw₂] at hs₂
      have hv₁ := hv₁.slot.trans hs₂
      have hI₁ := inv_havoc hI hP hRs hv₁
      have hfr₁ : fn.fp b b.body.length = true → fpWord w₁.memory = fe := fun h => by
        rw [SlotHavoc.fpWord hRs (hfn.fpHeap h) hv₁]; exact hfr h
      rcases hterm with ⟨vals, hd', hr⟩ | ⟨e, hd', hr⟩ | ⟨dest, m, hgo, hh, hm⟩
      · have hres : (runBodyO Ostuck E.c envM [] >>= fun e => runTerm e mblk.term).exec E.I w₁ =
            some (.ok (.done vals, w₁)) := by
          simpa [runBodyO, Fe.M.exec_pure] using hd'
        rcases hTerm' w₁ envH envM hI₁ hE _ hres with ⟨o, ho, hx⟩ | ⟨_, _, _, _, heq, _⟩ |
          ⟨vals', w', valsH, heq, hret, hI', hrr, hww, ws, hws⟩
        · exact ⟨_, nil, .halt o, Or.inr (Or.inr ⟨o, ho, rfl⟩), Or.inl ⟨o, rfl, Excuses.of_ok hx r⟩⟩
        · cases heq
        · simp only [Except.ok.injEq, Prod.mk.injEq, Next.done.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          subst hr
          exact ⟨_, nil, _, Or.inr (Or.inl ⟨valsH, hret, rfl⟩),
            Or.inr ⟨_, _, valsH, hst, g, rfl, rfl, hI', hgl, hrr,
              fun hrf => hfr₁ (hrf b hb ws hws)⟩⟩
      · have hres : (runBodyO Ostuck E.c envM [] >>= fun e => runTerm e mblk.term).exec E.I w₁ =
            some (.error e) := by
          simpa [runBodyO, Fe.M.exec_pure] using hd'
        rcases hTerm' w₁ envH envM hI₁ hE _ hres with ⟨o, ho, hx⟩ | ⟨_, _, _, _, heq, _⟩ |
          ⟨_, _, _, heq, _⟩
        · subst hr
          exact ⟨_, nil, .halt o, Or.inr (Or.inr ⟨o, ho, rfl⟩), Or.inl ⟨o, rfl, Excuses.of_error hx⟩⟩
        · cases heq
        · cases heq
      · have hres : (runBodyO Ostuck E.c envM [] >>= fun e => runTerm e mblk.term).exec E.I w₁ =
            some (.ok (.goto envM dest, w₁)) := by
          simpa [runBodyO, Fe.M.exec_pure] using hgo
        rcases hTerm' w₁ envH envM hI₁ hE _ hres with ⟨o, ho, hx⟩ |
          ⟨envM', d', db, dblk, heq, hgo', hdb, hstart, hedge⟩ | ⟨_, _, _, heq, _⟩
        · exact ⟨_, nil, .halt o, Or.inr (Or.inr ⟨o, ho, rfl⟩), Or.inl ⟨o, rfl, Excuses.of_ok hx r⟩⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq, Next.goto.injEq] at heq
          obtain ⟨⟨rfl, rfl⟩, -⟩ := heq
          have hsucc : db.id ∈ b.term.succs := by
            obtain ⟨pb, hpb, hpid, hs', -⟩ := hedge
            have h1 := hfn.blk pb hpb
            have h2 := hfn.blk b hb
            rw [hpid] at h1
            rw [h1] at h2
            cases Option.some.inj h2
            exact hs'
          obtain ⟨fo, hex, hfo⟩ := hG m hm _ (some mb) _ w₁ r hh db hdb dblk (some b.id) envH g g₀
            hst hst₀ hstart (fun p hp => ⟨mb, by cases hp; exact htb, rfl⟩) hedge hI₁ hP hgl hlt
            (fun envH₁ he => hfn.qEdge b hb envH hst db.id hQ hgo' db hdb rfl envH₁ he)
            (fun h => hfr₁ (hfn.freshEdge b hb db.id hsucc h))
          exact ⟨_, nil, fo, Or.inl ⟨db.id, hgo', hex⟩, hfo⟩
        · cases heq
    · -- The stores of `evm_revert_word` and of the word terminals.
      -- The stores miss the protected words: they lie in the footprint, or no word protected is
      -- below `0x40`.
      have hstI := hfn.stores.inh hP.toInhOk hb hp hlow
      rcases hT with ⟨e, D, -⟩ | ⟨env₂, w₂', w₂, D, hs₂, hsf, hterm⟩
      · exact (ExecSpBody.low_noErr hRs _ ms envM w e hlow hstI D).elim
      obtain rfl := hsf (by simp [Block.slotFree, LowTerm.memFree hrev])
      obtain ⟨W₀, W₂, hv₀, hrun, hvW₂⟩ := ExecSpBody.low_run Ostuck hRs _ ms envM w env₂ w₂ hlow D
      have hle : LowEqT W₂ w₂ := Havoc.lowEqT hRs.lo40 hvW₂
      have hI₀ := inv_havoc hI hP hRs hv₀
      rcases hterm with ⟨vals, hd', hr⟩ | ⟨e, hd', hr⟩ | ⟨dest, m, hgo, hh, hm⟩
      · obtain ⟨e', he'⟩ := lowTerm_exec hrev env₂ E.I w₂
        rw [he'] at hd'; cases hd'
      · obtain ⟨e₀, he₀, htr⟩ := lowTerm_excuses hrev hle hd'
        have hres : (runBodyO Ostuck E.c envM ms >>= fun e => runTerm e mblk.term).exec E.I W₀ =
            some (.error e₀) := by
          rw [exec_bind_ok hrun]; exact he₀
        rcases hTerm' W₀ envH envM hI₀ hE _ hres with ⟨o, ho, hx⟩ | ⟨_, _, _, _, heq, _⟩ |
          ⟨_, _, _, heq, _⟩
        · subst hr
          exact ⟨_, nil, .halt o, Or.inr (Or.inr ⟨o, ho, rfl⟩), Or.inl ⟨o, rfl, htr hx⟩⟩
        · cases heq
        · cases heq
      · obtain ⟨e', he'⟩ := lowTerm_exec hrev env₂ E.I w₂
        rw [he'] at hgo; cases hgo
    · -- `evm_return_code`: a section without a spill reserve, so nothing is protected and no
      -- byte changes between the statements.
      obtain rfl := hP.nil_of hnil
      have hR0 := (hnil fn.c.mf.name).1
      have hS0 := (hnil fn.c.mf.name).2
      have hRS0 : E.Res fn.c.mf.name ++ slotRanges (E.Slots fn.c.mf.name) = [] := by
        simp [hR0, hS0, slotRanges]
      subst hms0
      have hT' : BTail E (CallPSp P E S Dr fns) fn.c.mf [] sl mb mblk
          ([⟨[], .evm .codeCopy [imm 0, o, l]⟩] ++ []) envM w r n := hT
      obtain ⟨w₁, hv₁, hcase⟩ := btail_sandwich Ostuck hRs (shape_evm1 (nA := 3) rfl) hT'
      have hI₁ := inv_havoc hI hP hRs hv₁
      rcases hcase with ⟨env₂, w₂, w₃, hrun, hv₃, hT₂⟩ | ⟨e, hrun, rfl⟩ |
        ⟨env₂, w₂, s₂, hrun, hnk, -⟩
      · rcases hT₂ with ⟨e, D, -⟩ | ⟨env₄, w₄', w₄, D, hs₂, -, hterm⟩
        · obtain ⟨_, _, ho⟩ := ExecSpBody.nil_inv D
          cases ho
        obtain ⟨w₅, hv₅, ho⟩ := ExecSpBody.nil_inv D
        simp only [Except.ok.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        have hv := (hv₃.trans hv₅.slot).trans hs₂
        rw [hret] at hterm
        rcases hterm with ⟨vals, hd', -⟩ | ⟨e, hd', hr⟩ | ⟨dest, m, hgo, -⟩
        · exact absurd hd' evmReturn_not_ok
        · obtain ⟨e₀, he₀, htr⟩ := evmReturn_excuses
            (Havoc.lowEqT (fun r hr => by rw [hRS0] at hr; cases hr) hv)
            (Havoc.nil_byteAt hRS0 hv) hd'
          have hres : (runBodyO Ostuck E.c envM [⟨[], .evm .codeCopy [imm 0, o, l]⟩] >>= fun e =>
              runTerm e mblk.term).exec E.I w₁ = some (.error e₀) := by
            rw [exec_bind_ok hrun, hret]; exact he₀
          rcases hTerm' w₁ envH envM hI₁ hE _ hres with ⟨o', ho, hx⟩ | ⟨_, _, _, _, heq, _⟩ |
            ⟨_, _, _, heq, _⟩
          · subst hr
            exact ⟨_, nil, .halt o', Or.inr (Or.inr ⟨o', ho, rfl⟩), Or.inl ⟨o', rfl, htr hx⟩⟩
          · cases heq
          · cases heq
        · exact absurd hgo evmReturn_not_ok
      · rcases hTerm' w₁ envH envM hI₁ hE _ (exec_bind_error hrun) with ⟨o', ho, hx⟩ |
          ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, heq, _⟩
        · exact ⟨_, nil, .halt o', Or.inr (Or.inr ⟨o', ho, rfl⟩), Or.inl ⟨o', rfl, Excuses.of_error hx⟩⟩
        · cases heq
        · cases heq
      · exact absurd (fun x hx => absurd hx (by simp [KeptBy, hR0, hS0, InWords, InRanges])) hnk
  | succ k ih =>
    intro i hi mb ms cs hp mblk hmb g₀ hst₀ g hst w envH envM hI hP hE hgl hlt hQ hfr sl r hT
    obtain ⟨s, hs⟩ : ∃ s, b.body[i]? = some s :=
      ⟨b.body[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨vm', mb', ms', ds, hstm, hp'⟩ := pos_succ hp hs (hfn.walks b hb)
    rcases hfn.stmt b hb i s hs mb ms cs hp vm' mb' ms' ds hstm with ⟨hnc, hbh, hK⟩ |
      ⟨hnc, hbh, hK⟩ | hK | hK
    · -- A statement whose template is statements of its block.
      rw [drop_cons hs]
      obtain ⟨pre, hmsEq, hmb', hsh, -⟩ := hK g hst w envH envM hI hE
        fun hx h => (hfr h).trans (hfe hx)
      rw [hmsEq] at hT
      obtain ⟨w₁, hv₁, hcase⟩ := btail_sandwich Ostuck hRs hsh hT
      have hI₁ := inv_havoc hI hP hRs hv₁
      have hfr₁ : fn.fp b i = true → fpWord w₁.memory = fe := fun h => by
        rw [SlotHavoc.fpWord hRs (hfn.fpHeap h) hv₁]; exact hfr h
      obtain ⟨pre', hmsEq', -, -, hTO⟩ := hK g hst w₁ envH envM hI₁ hE
        fun hx h => (hfr₁ h).trans (hfe hx)
      obtain rfl : pre' = pre := List.append_cancel_right (hmsEq'.symm.trans hmsEq)
      rcases hcase with ⟨env₂, w₂, w₃, hrun, hv₃, hT₂⟩ | ⟨e, hrun, rfl⟩ |
        ⟨env₂, w₂, s₂, hrun, hnk, rfl⟩
      · rcases hTO Ostuck _ hrun with ⟨o, hall, hx⟩ |
          ⟨envM', w', heq, envH', hst', g', hI', hE', hgl', hc, hwl⟩
        · exact tail_halt hall (Excuses.of_ok hx r)
        · simp only [Except.ok.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have hP' := protOk_step hP hI₁ hI' hgl' (hwl.1 hnc).2.1 hfn.hRn hfn.hSn hfn.hRs
          have hI₃ := inv_havoc hI' hP' hRs hv₃
          rw [hmb'] at hp'
          exact tail_step hc (ih (i + 1) (by omega) mb ms' _ hp' mblk hmb g₀ hst₀ g' hst' w₃
            envH' env₂ hI₃ hP' hE' (hgl.trans hgl' hlt) hlt
            (hfn.qStep b hb i s hs envH hst envH' hst' hQ (hc [] _ ExecBody.nil))
            (fun h => by rw [SlotHavoc.fpWord hRs (hfn.fpHeap h) hv₃]; exact fp_step hfn.bumpsEq (fun h => hfn.freshHeap ⟨b.id, h⟩) hs hI₁ hfr₁ hwl h)
            _ r hT₂)
      · rcases hTO Ostuck _ hrun with ⟨o, hall, hx⟩ | ⟨_, _, heq, _⟩
        · exact tail_halt hall (Excuses.of_error hx)
        · cases heq
      · rcases hTO Ostuck _ hrun with ⟨o, hall, hx⟩ |
          ⟨envM', w', heq, envH', hst', g', hI', hE', hgl', hc, hwl⟩
        · exact tail_halt hall (Excuses.of_ok hx _)
        · exact absurd (writeLocal_kept (s := s₂) hP hRs (hwl.1 hnc).1 (by
            cases hbs : fn.F.bumpsStmt s
            · exact Or.inl ((hwl.1 hnc).2.2 hbs)
            · exact Or.inr (hbh hbs))) (by
            simp only [Except.ok.injEq, Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact hnk)
    · -- A diamond.
      rw [drop_cons hs]
      obtain ⟨mblk', cv, t₁, t₂, jb, pre₂, hmb₁, hbr, hjb, hms', harms, hshape, hstep⟩ := hK
      rw [hmb] at hmb₁
      obtain rfl := Option.some.inj hmb₁
      obtain ⟨W, hvW, hcase⟩ := dia_sp Ostuck hRs hbr hjb hms' harms hshape hT
      have hIW := inv_havoc hI hP hRs hvW
      have hfrW : fn.fp b i = true → fpWord W.memory = fe := fun h => by
        rw [SlotHavoc.fpWord hRs (hfn.fpHeap h) hvW]; exact hfr h
      rcases hcase with ⟨env₂, w₂, w₃, hrun, hv₃, hT₂⟩ | ⟨e, hrun, rfl⟩ |
        ⟨env₂, w₂, s₂, hrun, hnk, rfl⟩
      · rcases hstep g hst W envH envM hIW hE _ hrun with ⟨o, hall, hx⟩ |
          ⟨envM', w', heq, envH', hst', g', hI', hE', hgl', hc, hwl⟩
        · exact tail_halt hall (Excuses.of_ok hx r)
        · simp only [Except.ok.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have hP' := protOk_step hP hIW hI' hgl' (hwl.1 hnc).2.1 hfn.hRn hfn.hSn hfn.hRs
          have hI₃ := inv_havoc hI' hP' hRs hv₃
          exact tail_step hc (ih (i + 1) (by omega) mb' ms' _ hp' jb hjb g₀ hst₀ g' hst' w₃
            envH' env₂ hI₃ hP' hE' (hgl.trans hgl' hlt) hlt
            (hfn.qStep b hb i s hs envH hst envH' hst' hQ (hc [] _ ExecBody.nil))
            (fun h => by rw [SlotHavoc.fpWord hRs (hfn.fpHeap h) hv₃]; exact fp_step hfn.bumpsEq (fun h => hfn.freshHeap ⟨b.id, h⟩) hs hIW hfrW hwl h)
            _ r hT₂)
      · rcases hstep g hst W envH envM hIW hE _ hrun with ⟨o, hall, hx⟩ | ⟨_, _, heq, _⟩
        · exact tail_halt hall (Excuses.of_error hx)
        · cases heq
      · rcases hstep g hst W envH envM hIW hE _ hrun with ⟨o, hall, hx⟩ |
          ⟨envM', w', heq, envH', hst', g', hI', hE', hgl', hc, hwl⟩
        · exact tail_halt hall (Excuses.of_ok hx _)
        · exact absurd (writeLocal_kept (s := s₂) hP hRs (hwl.1 hnc).1 (by
            cases hbs : fn.F.bumpsStmt s
            · exact Or.inl ((hwl.1 hnc).2.2 hbs)
            · exact Or.inr (hbh hbs))) (by
            simp only [Except.ok.injEq, Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact hnk)
    · -- A call.
      rw [drop_cons hs]
      obtain ⟨gn, args, ds', args', hi', hmsEq, hmb', hcall⟩ := hK
      rw [hmsEq] at hT
      obtain ⟨w₁, hv₁, hcase⟩ := btail_call (s := ⟨ds', .call gn args'⟩) rfl hT
      have hI₁ := inv_havoc hI hP hRs hv₁
      have hfr₁ : fn.fp b i = true → fpWord w₁.memory = fe := fun h => by
        rw [SlotHavoc.fpWord hRs (hfn.fpHeap h) hv₁]; exact hfr h
      rcases hcase with ⟨vs, vals, ws, w', w'', env', ha, hws, hdis, hg, hb', hvc, hT₂⟩ |
        ⟨vs, ws, e, ha, hws, hdis, hg, rfl⟩
      · have hco := (hcall inh g hst w₁ envH envM vs ws hI₁ hP hE ha hws hdis).2 vals w' env' hg hb'
        rcases hco with ⟨o, hall, hx⟩ |
          ⟨envM', w'', heq, envH', hst', g', hI', hE', hgl', hc, hsh, hkp⟩
        · exact tail_halt hall (Excuses.of_ok hx r)
        · simp only [Except.ok.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have hP' := protOk_ret hP hI' hgl' hsh hfn.hRs
          rw [hmb'] at hp'
          exact tail_step hc (ih (i + 1) (by omega) mb ms' _ hp' mblk hmb g₀ hst₀ g' hst' w''
            envH' env' (inv_havoc hI' hP' hRs hvc) hP' hE' (hgl.trans hgl' hlt) hlt
            (hfn.qStep b hb i s hs envH hst envH' hst' hQ (hc [] _ ExecBody.nil))
            (fun h => by
              rw [SlotHavoc.fpWord hRs (hfn.fpHeap h) hvc]
              exact fp_step (g' := g') (hst' := hst') hfn.bumpsEq (fun h => hfn.freshHeap ⟨b.id, h⟩)
                hs hI₁ hfr₁ ⟨fun hne => absurd hi' (hne gn args), hkp⟩ h) _ r hT₂)
      · have hco := (hcall inh g hst w₁ envH envM vs ws hI₁ hP hE ha hws hdis).1 e hg
        rcases hco with ⟨o, hall, hx⟩ | ⟨_, _, heq, _⟩
        · exact tail_halt hall (Excuses.of_error hx)
        · cases heq
    · -- A terminal fixed buffer: the rest of the function.
      exact hK inh g₀ hst₀ fe g hst w envH envM n hI hP hE hQ mblk hmb sl r hT

/-- The arguments the callee is given are still related when it gets the live blocks that miss its
    footprint: the blocks the arguments point into do. -/
theorem argRel_shrink {fn : Fn} {g : Ghost} {hst : H.State} {vs : List H.Val} {args : List Val}
    (h : ArgRelSp S fn g hst vs args) : ArgRel S fn (gCall fn.F.fpf g hst) hst vs args := by
  obtain ⟨⟨hl1, hl2, hper⟩, hdisj⟩ := h
  refine ⟨hl1, hl2, fun j p v a hp hv ha => ?_⟩
  obtain ⟨m, rfl, hf, hr, ho, hor⟩ := hper j p v a hp hv ha
  refine ⟨m, rfl, hf, ?_, ho, ?_⟩
  · cases v with
    | agg _ => agg_absurd
    | cref _ _ _ => agg_absurd
    | int => exact hr
    | ptr b o => exact hr
  · cases v with
    | agg _ => agg_absurd
    | cref _ _ _ => agg_absurd
    | int => trivial
    | ptr b o =>
      have hd := hdisj _ (List.mem_of_getElem? hv) b o rfl
      rcases hor with hh | ⟨hl, hsite⟩
      · exact Or.inl hh
      · rcases hd with hh | ⟨-, hdis⟩
        · exact Or.inl hh
        · exact Or.inr ⟨⟨hl, Or.inr hdis⟩, hsite⟩

/-- A function's run, matched by H's, is matched with the ghost the caller gets back. -/
theorem frel_shrink {fn : Fn} {g : Ghost} {hst : H.State} {fe : Nat} {fo : FOut}
    {r : Except (Exit World) (List Val × World)} (hlt : ∀ b, g.live b → b < hst.blocks.size)
    (h : FRel S Dr fn (gCall fn.F.fpf g hst) hst fe fo r) : FRelSp S Dr fn g hst fe fo r := by
  rcases h with h | ⟨vals, w', valsH, hst', g', hr, hfo, hI', hle, hrr, hfr⟩
  · exact Or.inl h
  · exact Or.inr ⟨vals, w', valsH, hst', gRet g g' hst, hr, hfo, gRet_inv hI', gRet_le hlt hle, hrr,
      fun b hb => hb.2, hfr⟩

/-- The blocks of a function, by induction on the number of blocks a run goes through. -/
theorem blocks_sim_sp {low : Module} {fn : Fn} (hfn : FnOkSp P S Dr Q low E fns fn)
    (hFP : ∀ kg fg, fns kg = some fg → E.FP fg.f.name = fg.F.fpf) {fe : Nat}
    (hfe : fn.exactFn → fe = S.e) {inh : List Nat} :
    ∀ n env prev id w r, SzB E (CallPSp P E S Dr fns) fn.c.mf inh env prev id w r n →
      RS P S Dr Q E fn fe inh env prev id w r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro env prev id w r hD b hb mblk pH envH g g₀ hst hst₀ hstart hprev hedge hI hP hgl hlt hQe
      hfr0
    have hblk := start_block hstart
    obtain ⟨b', env₁, w₀, hb', hen, hs₀, hbt⟩ := hD.btail
    have hbm : b' = mblk := Option.some.inj (hb'.symm.trans hblk)
    rw [hbm] at hbt hen
    obtain ⟨envH₁, he, hE⟩ := hfn.phi b hb id mblk hstart pH prev g hst envH env w env₁ hedge hprev hen
    have hRs := hfn.hRs
    have hv₀ := hs₀
    refine tail_blocks (hfn.blk b hb) he ?_
    have := walk_sim_sp hfn hFP hfe (n := n)
      (fun m hm env prev id w r hD' => ih m hm env prev id w r hD')
      hb b.body.length 0 (by omega) id mblk.body (fn.cs b.id) (pos_zero hstart) mblk hblk g₀ hst₀ g hst
      w₀ envH₁ env₁ (inv_havoc hI hP hRs hv₀) hP hE hgl hlt (hQe envH₁ he)
      (fun h => by
        rw [SlotHavoc.fpWord hRs (hfn.fpHeap h) hv₀]
        exact hfr0 (by unfold Fn.fp fpFresh at h; simpa [Fn.startFresh] using h)) true r hbt
    simpa only [List.drop_zero] using this

/-- A function run `ExecSp` allows, with calls as `ExecSp` allows, satisfies the call contract. -/
theorem func_sim_sp {low : Module} (hEm : E.m = low)
    (hall : ∀ kg fg, fns kg = some fg → FnOkSp P S Dr Q low E fns fg)
    (hFP : ∀ kg fg, fns kg = some fg → E.FP fg.f.name = fg.F.fpf) :
    ∀ inh name args w r, SpRun E (CallPSp P E S Dr fns) inh name args w r →
      CallPSp P E S Dr fns inh name args w r := by
  rintro inh name args w r ⟨f, entry, env, hf, he, hbind, hD⟩ kg fg hfg hname vs g hst hI hInh hArg
    hex
  have hfn := hall kg fg hfg
  subst hname
  rw [hEm, hfn.hname] at hf
  obtain rfl := Option.some.inj hf.symm
  obtain ⟨e, me, be, ebl, hhe, hme, hstart, hent, hbind'⟩ := hfn.entry
  rw [hme] at he
  obtain rfl := Option.some.inj he.symm
  -- What the callee is given.
  have hI₁ : Inv S hst w (gCall fg.F.fpf g hst) := gCall_inv _ hI
  have hP₁ : ProtOk S E fg.F.fpf fg.c.mf.name inh (gCall fg.F.fpf g hst) hst :=
    protOk_gCall hI hInh hfn.hRfp hfn.hSfp hfn.hRs
  have hArg₁ := argRel_shrink hArg
  obtain ⟨envH, hbv, hedge⟩ := hbind' args vs _ hst env w hArg₁ hbind
  obtain ⟨n, hn⟩ := ExecSpBlocks.toSz hD
  refine ?_
  have hR : ∀ (prev : Option Nat) (id : Nat) (n : Nat) (env' : Env) (w' : World),
      id = be → Inv S hst w' (gCall fg.F.fpf g hst) →
      SzB E (CallPSp P E S Dr fns) fg.c.mf inh env' prev id w' r n →
      (∀ p, (none : Option Nat) = some p → ∃ tp, fg.tb.find? p = some tp ∧ prev = some tp) →
      EdgeRel S fg (gCall fg.F.fpf g hst) hst none e envH env' →
      (S.hasHeap = true → fpWord w'.memory = fpWord w.memory) →
      ∃ fo, ExecFunc P E.I fg.f.name vs hst fo ∧ FRelSp S Dr fg g hst (fpWord w.memory) fo r := by
    intro prev id n' env' w' hid hI' hD' hprev hedge' hfw
    subst hid
    obtain ⟨fo, hexf, hfr⟩ := blocks_sim_sp hfn hFP hex n' env' prev id w' r hD'
      e (mem_of_head hhe) ebl none envH _ _ hst hst hstart hprev hedge' hI' hP₁ (GhostLe.refl _ _ _)
      hI₁.live_lt (fun envH₁ hen => hfn.qEntry e hhe vs envH hbv envH₁ hen)
      fun h => hfw (hfn.freshHeap ⟨_, h⟩)
    exact ⟨fo, ExecFunc.mk hfn.hsrc hhe hbv hexf, frel_shrink hI.live_lt hfr⟩
  rcases hent with hid | ⟨hph, hmb0, hterm0⟩
  · rw [hid] at hn
    exact hR none be n env w rfl hI₁ hn (fun p hp => by cases hp) hedge fun _ => rfl
  · -- The entry block only jumps to the first block of the region.
    have hmeb : fg.c.mf.block? entry.id = some entry := head_block hme
    cases hn with
    | goto hb he' hs₀ hbody hs₂ _ ht h' =>
      rw [hmeb] at hb
      obtain rfl := Option.some.inj hb
      rw [enter_nil hph] at he'
      simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at he'
      obtain ⟨rfl, -⟩ := he'
      rw [hmb0] at hbody
      obtain ⟨w₂, hv₂, ho⟩ := ExecSpBody.nil_inv hbody
      simp only [Except.ok.injEq, Prod.mk.injEq] at ho
      obtain ⟨henv, hw₂⟩ := ho
      rw [hterm0] at ht
      have hj := runTerm_jump_inv ht
      simp only [Except.ok.injEq, Prod.mk.injEq, Next.goto.injEq] at hj
      obtain ⟨⟨-, hdest⟩, -⟩ := hj
      rw [hdest] at h'
      rw [hw₂] at hs₂
      have hv₂ := (hs₀.trans hv₂.slot).trans hs₂
      have hI₂ := inv_havoc hI₁ hP₁ hfn.hRs hv₂
      have hfw := fun hh => SlotHavoc.fpWord hfn.hRs hh hv₂
      rw [henv] at h'
      exact hR (some entry.id) be _ _ _ rfl hI₂ h' (fun p hp => by cases hp) hedge hfw
    | done hb he' _ hbody _ _ ht =>
      rw [hmeb] at hb
      obtain rfl := Option.some.inj hb
      rw [hterm0] at ht
      have hj := runTerm_jump_inv ht
      cases hj
    | termExit hb he' _ hbody _ _ ht =>
      rw [hmeb] at hb
      obtain rfl := Option.some.inj hb
      rw [hterm0] at ht
      have hj := runTerm_jump_inv ht
      cases hj
    | bodyExit hb he' _ hbody =>
      rw [hmeb] at hb
      obtain rfl := Option.some.inj hb
      rw [hmb0] at hbody
      obtain ⟨w₂, hv₂, ho⟩ := ExecSpBody.nil_inv hbody
      cases ho

/-- Every run `ExecSp` allows of a function of the section satisfies the call contract. -/
theorem callPSp_execSp {low : Module} (hEm : E.m = low)
    (hall : ∀ kg fg, fns kg = some fg → FnOkSp P S Dr Q low E fns fg)
    (hFP : ∀ kg fg, fns kg = some fg → E.FP fg.f.name = fg.F.fpf) {inh : List Nat} {name : String}
    {args : List Val} {w : World} {r : Except (Exit World) (List Val × World)}
    (h : ExecSp E inh name args w r) : CallPSp P E S Dr fns inh name args w r :=
  ExecSp.induction (E := E) (P := CallPSp P E S Dr fns)
    (fun inh name args w r hrun => func_sim_sp hEm hall hFP inh name args w r hrun) h

end sim

end Fe.Sonatina.Stage3.Place
