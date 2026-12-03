import Fe.Sonatina.Stage3.Place.SpillDia
import Fe.Sonatina.Stage3.Place.SpillCall

/-!
# Slice 1 against `ExecSp` (S-3)

Every run of the lowered machine module that `ExecSp` allows, from the entry free-pointer store, is
matched by a run of H (`callPSp_execSp`).  The proof is `Sim.lean`'s, with the machine side a
derivation instead of a run under an oracle:

- A function's blocks (`blocks_sim_sp`): strong induction on the number of further blocks of the
  run (`SzB`), so that a diamond's template, which spans the blocks it skips over, reaches the
  continuation after the join.  Inside a block the walk (`walk_sim_sp`) goes statement by statement
  over the source's, matching the machine's `BTail`.
- A statement that is no call or diamond: the havocs move to the ends of its template
  (`btail_sandwich`) and the template runs exactly, at a world the invariant holds of (`inv_havoc`).
  The statement is the one of `TemplOk`; a step that changes the reserve or a protected word is
  one H ends in `ub` (`StepOk`'s `WriteLocal`).
- A call: the callee's run is `ExecSp`'s, by induction on `ExecSp` (`func_sim_sp`): it gets the live
  blocks that miss its footprint (`gCall`), and the caller gets back those it had that are still
  live (`gRet`).
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

theorem Module.func_name {m : Module} {name : String} {f : Func} (h : m.func? name = some f) :
    f.name = name := by
  unfold Module.func? at h
  simpa using List.find?_some h

/-! ## The obligations of a function -/

section obl

variable (P : HSection) (S : SecFacts) (Dr : Derived) (E : SpEnv)

/-- A statement whose template is statements of its block, no call and no diamond, in the shape
    `sandwich` takes: run from any world the invariant holds of, they end as H's step does. -/
def StdKSp (fn : Fn) (b : HBlock) (i : Nat) (s : HStmt) (mb : Nat) (ms : List Stmt) (mb' : Nat)
    (ms' : List Stmt) : Prop :=
  (∀ callee args, s.inst ≠ .base (.call callee args)) ∧
  ∀ g hst w envH envM, Inv S hst w g → EnvRel S.z fn.F g hst envH envM (fn.live b i) →
    ∃ pre, ms = pre ++ ms' ∧ mb' = mb ∧ TemplShape E.c E.I pre ∧
      TemplOk P E.I E.c S fn.F g hst w envH envM s (fn.live b (i + 1)) pre

/-- A statement whose template branches (the dynamic `evm_mload_bytes`, the heap base clamp). -/
def DiaKSp (fn : Fn) (b : HBlock) (i : Nat) (s : HStmt) (mb : Nat) (ms : List Stmt) (mb' : Nat)
    (ms' : List Stmt) : Prop :=
  (∀ callee args, s.inst ≠ .base (.call callee args)) ∧
  ∃ mblk cv t₁ t₂ jb pre₂, fn.c.mf.block? mb = some mblk ∧ mblk.term = .br cv t₁ t₂ ∧
    fn.c.mf.block? mb' = some jb ∧ jb.body = pre₂ ++ ms' ∧
    (∀ a, (a = t₁ ∨ a = t₂) → a ≠ mb' →
      ∃ ab, fn.c.mf.block? a = some ab ∧ ab.phis = [] ∧ ab.term = .jump mb') ∧
    DiaShape E.c E.I fn.c.mf ms t₁ t₂ mb' pre₂ ∧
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
      Inv S hst w g → ProtOk S fn.F.fpf (E.Res fn.c.mf.name) inh g hst →
      EnvRel S.z fn.F g hst envH envM (fn.live b i) →
      (args'.mapM (evalOperand envM)).exec E.I w = some (.ok (vs, w)) →
      (∀ x ∈ ws, ∃ r ∈ E.Res fn.c.mf.name, r.1 ≤ x ∧ x + 32 ≤ r.2) →
      (∀ x ∈ ws, ∀ r ∈ E.FP gn, r.2 ≤ x ∨ x + 32 ≤ r.1) →
      (∀ e, CallPSp P E.I S Dr fns (inh ++ ws) gn vs w (.error e) →
        CallOk P E.I S fn.F g hst envH s (fn.live b (i + 1)) (.error e)) ∧
      (∀ vals w' env', CallPSp P E.I S Dr fns (inh ++ ws) gn vs w (.ok (vals, w')) →
        (bind envM ds' vals).exec E.I w' = some (.ok (env', w')) →
        CallOk P E.I S fn.F g hst envH s (fn.live b (i + 1)) (.ok (env', w')))

/-- Every statement of every block, where the walk reaches it, is one of the three kinds. -/
def StmtOblSp (fns : Nat → Option Fn) (fn : Fn) : Prop :=
  ∀ b ∈ fn.f.blocks, ∀ i s, b.body[i]? = some s → ∀ mb ms cs, fn.pos b i = some (mb, ms, cs) →
    ∀ vm' mb' ms' ds, stmt fn.c true fn.F.vm s mb ms (calleeOf s cs).1 = some (vm', mb', ms', ds) →
      StdKSp P S E fn b i s mb ms mb' ms' ∨ DiaKSp P S E fn b i s mb ms mb' ms' ∨
      CallKSp P S Dr E fns fn b i s mb ms mb' ms'

end obl

/-- What the simulation fixes about one source function. -/
structure FnOkSp (P : HSection) (S : SecFacts) (Dr : Derived) (Q : Fn → HBlock → Nat → HEnv → Prop)
    (low : Module) (E : SpEnv) (fns : Nat → Option Fn) (fn : Fn) : Prop where
  hname : low.func? fn.f.name = some fn.c.mf
  hsrc : P.module.func? fn.f.name = some fn.f
  blk : ∀ b ∈ fn.f.blocks, fn.f.block? b.id = some b
  walks : ∀ b ∈ fn.f.blocks, (fn.pos b b.body.length).isSome
  entry : EntryObl P E.I S fn
  phi : PhiObl P E.I S fn
  stmt : StmtOblSp P S Dr E fns fn
  term : TermObl E.I E.c S Dr fn
  tshape : ∀ b ∈ fn.f.blocks, ∀ mb ms cs, fn.pos b b.body.length = some (mb, ms, cs) →
    ∀ mblk, fn.c.mf.block? mb = some mblk →
      ms = [] ∨ ((∀ s ∈ ms, LowStmt s) ∧ mblk.term = .evmRevert (imm 0) (imm 36))
  qEntry : ∀ e, fn.f.blocks.head? = some e → ∀ vs envH,
    bindVals P.module.structs {} fn.f.params vs = some envH →
    ∀ envH₁, H.enter P.module.structs envH none e = some envH₁ → Q fn e 0 envH₁
  qStep : ∀ b ∈ fn.f.blocks, ∀ i s, b.body[i]? = some s → ∀ envH hst envH' hst', Q fn b i envH →
    ExecBody P E.I envH [s] hst (.cont envH' hst') → Q fn b (i + 1) envH'
  qEdge : ∀ b ∈ fn.f.blocks, ∀ envH hst d, Q fn b b.body.length envH →
    stepTerm E.I envH hst b.term = .goto d → ∀ db ∈ fn.f.blocks, db.id = d →
    ∀ envH₁, H.enter P.module.structs envH (some b.id) db = some envH₁ → Q fn db 0 envH₁
  hRs : ResOk S (E.Res fn.c.mf.name)
  hRfp : ∀ r ∈ E.Res fn.c.mf.name, r ∈ fn.F.fpf
  hRn : ∀ s rr, fn.F.R.find? s = some rr → rr ∈ fn.F.fpf ∧ ∀ r ∈ E.Res fn.c.mf.name, Disj r rr

/-! ## The simulation -/

section sim

variable {P : HSection} {S : SecFacts} {Dr : Derived} {Q : Fn → HBlock → Nat → HEnv → Prop}
  {E : SpEnv} {fns : Nat → Option Fn}

/-- What the induction on blocks says of a block run (`Sim.lean`'s `BQ`, for the start of a source
    block's region): from related states it is matched by H's run of the source block. -/
def RS (P : HSection) (S : SecFacts) (Dr : Derived) (Q : Fn → HBlock → Nat → HEnv → Prop)
    (E : SpEnv) (fn : Fn) (inh : List Nat) (env : Env) (prev : Option Nat) (id : Nat) (w : World)
    (r : Except (Exit World) (List Val × World)) : Prop :=
  ∀ b ∈ fn.f.blocks, ∀ mblk pH envH g g₀ hst hst₀, fn.start b = some (id, mblk) →
    PrevOk fn pH prev → EdgeRel S fn g hst pH b envH env → Inv S hst w g →
    ProtOk S fn.F.fpf (E.Res fn.c.mf.name) inh g hst → GhostLe fn.F.fpf g₀ g hst₀ hst →
    (∀ b, g₀.live b → b < hst₀.blocks.size) →
    (∀ envH₁, H.enter P.module.structs envH pH b = some envH₁ → Q fn b 0 envH₁) →
    ∃ fo, ExecBlocks P E.I fn.f envH pH b.id hst fo ∧ FRel S Dr fn g₀ hst₀ fo r

/-- The walk of a source block's statements, inside the induction on blocks: from the point before
    statement `i`, related, every machine run of the rest of the block and the blocks after it that
    `ExecSp` allows is matched by H's run of the rest of the source block. -/
theorem walk_sim_sp {low : Module} {fn : Fn} (hfn : FnOkSp P S Dr Q low E fns fn)
    (hFP : ∀ kg fg, fns kg = some fg → E.FP fg.f.name = fg.F.fpf) {inh : List Nat} {n : Nat}
    (hG : ∀ m, m < n → ∀ env prev id w r, SzB E (CallPSp P E.I S Dr fns) fn.c.mf inh env prev id w r m →
      RS P S Dr Q E fn inh env prev id w r)
    {b : HBlock} (hb : b ∈ fn.f.blocks) :
    ∀ k i, i + k = b.body.length → ∀ mb ms cs, fn.pos b i = some (mb, ms, cs) →
    ∀ mblk, fn.c.mf.block? mb = some mblk →
    ∀ g₀ hst₀ g hst w envH envM, Inv S hst w g →
      ProtOk S fn.F.fpf (E.Res fn.c.mf.name) inh g hst →
      EnvRel S.z fn.F g hst envH envM (fn.live b i) → GhostLe fn.F.fpf g₀ g hst₀ hst →
      (∀ b, g₀.live b → b < hst₀.blocks.size) → Q fn b i envH →
      ∀ r, BTail E (CallPSp P E.I S Dr fns) fn.c.mf inh mb mblk ms envM w r n →
        Tail P E.I S Dr fn g₀ hst₀ b (b.body.drop i) envH hst r := by
  have hd : ∀ r ∈ E.Res fn.c.mf.name, 0x60 ≤ r.1 := fun r hr => (hfn.hRs r hr).1
  intro k
  induction k with
  | zero =>
    intro i hi mb ms cs hp mblk hmb g₀ hst₀ g hst w envH envM hI hP hE hgl hlt hQ r hT
    simp only [Nat.add_zero] at hi
    subst hi
    obtain ⟨htb, hTerm⟩ := hfn.term b hb mb ms cs hp
    have hTerm' := hTerm mblk hmb Ostuck g hst
    have hinh : ∀ x ∈ inh, 0x60 ≤ x := fun x hx => (hP.inh_lo x hx).1
    rw [List.drop_length]
    have nil := ExecBody.nil (P := P) (I := E.I) (env := envH) (st := hst)
    rcases hfn.tshape b hb mb ms cs hp mblk hmb with hms0 | ⟨hlow, hrev⟩
    · -- No statement before the terminator.
      subst hms0
      rcases hT with ⟨e, D, -⟩ | ⟨env₂, w₂, D, hterm⟩
      · obtain ⟨w₁, hv₁, ho⟩ := ExecSpBody.nil_inv D
        cases ho
      obtain ⟨w₁, hv₁, ho⟩ := ExecSpBody.nil_inv D
      simp only [Except.ok.injEq, Prod.mk.injEq] at ho
      obtain ⟨henv, hw₂⟩ := ho
      rw [henv, hw₂] at hterm
      have hI₁ := inv_havoc hI hP hd hv₁
      rcases hterm with ⟨vals, hd', hr⟩ | ⟨e, hd', hr⟩ | ⟨dest, m, hgo, hh, hm⟩
      · have hres : (runBodyO Ostuck E.c envM [] >>= fun e => runTerm e mblk.term).exec E.I w₁ =
            some (.ok (.done vals, w₁)) := by
          simpa [runBodyO, Fe.M.exec_pure] using hd'
        rcases hTerm' w₁ envH envM hI₁ hE _ hres with ⟨o, ho, hx⟩ | ⟨_, _, _, _, heq, _⟩ |
          ⟨vals', w', valsH, heq, hret, hI', hrr⟩
        · exact ⟨_, nil, .halt o, Or.inr (Or.inr ⟨o, ho, rfl⟩), Or.inl ⟨o, rfl, Excuses.of_ok hx r⟩⟩
        · cases heq
        · simp only [Except.ok.injEq, Prod.mk.injEq, Next.done.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          subst hr
          exact ⟨_, nil, _, Or.inr (Or.inl ⟨valsH, hret, rfl⟩),
            Or.inr ⟨_, _, valsH, hst, g, rfl, rfl, hI', hgl, hrr⟩⟩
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
          obtain ⟨fo, hex, hfr⟩ := hG m hm _ (some mb) _ w₁ r hh db hdb dblk (some b.id) envH g g₀
            hst hst₀ hstart (fun p hp => ⟨mb, by cases hp; exact htb, rfl⟩) hedge hI₁ hP hgl hlt
            (fun envH₁ he => hfn.qEdge b hb envH hst db.id hQ hgo' db hdb rfl envH₁ he)
          exact ⟨_, nil, fo, Or.inl ⟨db.id, hgo', hex⟩, hfr⟩
        · cases heq
    · -- The stores of `evm_revert_word`.
      rcases hT with ⟨e, D, -⟩ | ⟨env₂, w₂, D, hterm⟩
      · exact (ExecSpBody.low_noErr hd hinh ms envM w e hlow D).elim
      obtain ⟨W₂, hrun, hvW₂⟩ := ExecSpBody.low_run Ostuck hd hinh ms envM w env₂ w₂ hlow D
      have hle : LowEq W₂ w₂ := Havoc.lowEq hd hvW₂
      rcases hterm with ⟨vals, hd', hr⟩ | ⟨e, hd', hr⟩ | ⟨dest, m, hgo, hh, hm⟩
      · rw [hrev, exec_revert036] at hd'; cases hd'
      · have hres : (runBodyO Ostuck E.c envM ms >>= fun e => runTerm e mblk.term).exec E.I w =
            some (.error e) := by
          rw [exec_bind_ok hrun, hrev]
          exact revert036_lowEq hle (by rw [← hrev]; exact hd')
        rcases hTerm' w envH envM hI hE _ hres with ⟨o, ho, hx⟩ | ⟨_, _, _, _, heq, _⟩ |
          ⟨_, _, _, heq, _⟩
        · subst hr
          exact ⟨_, nil, .halt o, Or.inr (Or.inr ⟨o, ho, rfl⟩), Or.inl ⟨o, rfl, Excuses.of_error hx⟩⟩
        · cases heq
        · cases heq
      · rw [hrev, exec_revert036] at hgo; cases hgo
  | succ k ih =>
    intro i hi mb ms cs hp mblk hmb g₀ hst₀ g hst w envH envM hI hP hE hgl hlt hQ r hT
    obtain ⟨s, hs⟩ : ∃ s, b.body[i]? = some s :=
      ⟨b.body[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨vm', mb', ms', ds, hstm, hp'⟩ := pos_succ hp hs (hfn.walks b hb)
    rw [drop_cons hs]
    rcases hfn.stmt b hb i s hs mb ms cs hp vm' mb' ms' ds hstm with ⟨hnc, hK⟩ | ⟨hnc, hK⟩ | hK
    · -- A statement whose template is statements of its block.
      obtain ⟨pre, hmsEq, hmb', hsh, -⟩ := hK g hst w envH envM hI hE
      rw [hmsEq] at hT
      obtain ⟨w₁, hv₁, hcase⟩ := btail_sandwich Ostuck hd hsh hT
      have hI₁ := inv_havoc hI hP hd hv₁
      obtain ⟨pre', hmsEq', -, -, hTO⟩ := hK g hst w₁ envH envM hI₁ hE
      obtain rfl : pre' = pre := List.append_cancel_right (hmsEq'.symm.trans hmsEq)
      rcases hcase with ⟨env₂, w₂, w₃, hrun, hv₃, hT₂⟩ | ⟨e, hrun, rfl⟩ |
        ⟨env₂, w₂, hrun, hnk, rfl⟩
      · rcases hTO Ostuck _ hrun with ⟨o, hall, hx⟩ |
          ⟨envM', w', heq, envH', hst', g', hI', hE', hgl', hc, hwl⟩
        · exact tail_halt hall (Excuses.of_ok hx r)
        · simp only [Except.ok.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have hP' := protOk_step hP hI₁ hI' hgl' (hwl hnc).2 hfn.hRn hfn.hRs
          have hI₃ := inv_havoc hI' hP' hd hv₃
          rw [hmb'] at hp'
          exact tail_step hc (ih (i + 1) (by omega) mb ms' _ hp' mblk hmb g₀ hst₀ g' hst' w₃
            envH' env₂ hI₃ hP' hE' (hgl.trans hgl' hlt) hlt
            (hfn.qStep b hb i s hs envH hst envH' hst' hQ (hc [] _ ExecBody.nil)) r hT₂)
      · rcases hTO Ostuck _ hrun with ⟨o, hall, hx⟩ | ⟨_, _, heq, _⟩
        · exact tail_halt hall (Excuses.of_error hx)
        · cases heq
      · rcases hTO Ostuck _ hrun with ⟨o, hall, hx⟩ |
          ⟨envM', w', heq, envH', hst', g', hI', hE', hgl', hc, hwl⟩
        · exact tail_halt hall (Excuses.of_ok hx _)
        · exact absurd (writeLocal_kept hP hd (hwl hnc).1) (by
            simp only [Except.ok.injEq, Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact hnk)
    · -- A diamond.
      obtain ⟨mblk', cv, t₁, t₂, jb, pre₂, hmb₁, hbr, hjb, hms', harms, hshape, hstep⟩ := hK
      rw [hmb] at hmb₁
      obtain rfl := Option.some.inj hmb₁
      obtain ⟨W, hvW, hcase⟩ := dia_sp Ostuck hd hbr hjb hms' harms hshape hT
      have hIW := inv_havoc hI hP hd hvW
      rcases hcase with ⟨env₂, w₂, w₃, hrun, hv₃, hT₂⟩ | ⟨e, hrun, rfl⟩ |
        ⟨env₂, w₂, hrun, hnk, rfl⟩
      · rcases hstep g hst W envH envM hIW hE _ hrun with ⟨o, hall, hx⟩ |
          ⟨envM', w', heq, envH', hst', g', hI', hE', hgl', hc, hwl⟩
        · exact tail_halt hall (Excuses.of_ok hx r)
        · simp only [Except.ok.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have hP' := protOk_step hP hIW hI' hgl' (hwl hnc).2 hfn.hRn hfn.hRs
          have hI₃ := inv_havoc hI' hP' hd hv₃
          exact tail_step hc (ih (i + 1) (by omega) mb' ms' _ hp' jb hjb g₀ hst₀ g' hst' w₃
            envH' env₂ hI₃ hP' hE' (hgl.trans hgl' hlt) hlt
            (hfn.qStep b hb i s hs envH hst envH' hst' hQ (hc [] _ ExecBody.nil)) r hT₂)
      · rcases hstep g hst W envH envM hIW hE _ hrun with ⟨o, hall, hx⟩ | ⟨_, _, heq, _⟩
        · exact tail_halt hall (Excuses.of_error hx)
        · cases heq
      · rcases hstep g hst W envH envM hIW hE _ hrun with ⟨o, hall, hx⟩ |
          ⟨envM', w', heq, envH', hst', g', hI', hE', hgl', hc, hwl⟩
        · exact tail_halt hall (Excuses.of_ok hx _)
        · exact absurd (writeLocal_kept hP hd (hwl hnc).1) (by
            simp only [Except.ok.injEq, Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact hnk)
    · -- A call.
      obtain ⟨gn, args, ds', args', hi', hmsEq, hmb', hcall⟩ := hK
      rw [hmsEq] at hT
      obtain ⟨w₁, hv₁, hcase⟩ := btail_call (s := ⟨ds', .call gn args'⟩) rfl hT
      have hI₁ := inv_havoc hI hP hd hv₁
      rcases hcase with ⟨vs, vals, ws, w', env', ha, hws, hdis, hg, hb', hT₂⟩ |
        ⟨vs, ws, e, ha, hws, hdis, hg, rfl⟩
      · have hco := (hcall inh g hst w₁ envH envM vs ws hI₁ hP hE ha hws hdis).2 vals w' env' hg hb'
        rcases hco with ⟨o, hall, hx⟩ |
          ⟨envM', w'', heq, envH', hst', g', hI', hE', hgl', hc, hsh⟩
        · exact tail_halt hall (Excuses.of_ok hx r)
        · simp only [Except.ok.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have hP' := protOk_ret hP hI' hgl' hsh hfn.hRs
          rw [hmb'] at hp'
          exact tail_step hc (ih (i + 1) (by omega) mb ms' _ hp' mblk hmb g₀ hst₀ g' hst' w'
            envH' env' hI' hP' hE' (hgl.trans hgl' hlt) hlt
            (hfn.qStep b hb i s hs envH hst envH' hst' hQ (hc [] _ ExecBody.nil)) r hT₂)
      · have hco := (hcall inh g hst w₁ envH envM vs ws hI₁ hP hE ha hws hdis).1 e hg
        rcases hco with ⟨o, hall, hx⟩ | ⟨_, _, heq, _⟩
        · exact tail_halt hall (Excuses.of_error hx)
        · cases heq

end sim

end Fe.Sonatina.Stage3.Place
