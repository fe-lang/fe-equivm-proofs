import Fe.Sonatina.Link2.HeapWalk
import Fe.Sonatina.Link2.BodySim

/-!
# The walk of the heap tier is sound

A run of a function's blocks from where the checker's state and facts hold (`WalkAt`) is the spec's, if `walk` accepts
the rest of the function (`walk_sound`): by induction on the walk's fuel, each step of it taking a part off the run
(`RestRun`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection BOut FOut stepTerm bindVals evalOp ExecBody
  ExecBlocks ExecFunc)

/-! ## The run from inside a block -/

/-- The run of the instructions `is` and the terminator `tm` left of block `u`, and of what follows. -/
inductive RestRun (S : HSection) (I : ExecutionEnv) (f : HFunc) (u : Nat) (tm : HTerm) (env : HEnv)
    (is : List HStmt) (hs : Fe.Sonatina.H.State) : FOut → Prop
  | goto {env₂ : HEnv} {hs₂ : Fe.Sonatina.H.State} {dest : Nat} {o : FOut}
      (hbody : ExecBody S I env is hs (.cont env₂ hs₂)) (ht : stepTerm I env₂ hs₂ tm = .goto dest)
      (hr : ExecBlocks S I f env₂ (some u) dest hs₂ o) : RestRun S I f u tm env is hs o
  | ret {env₂ : HEnv} {hs₂ : Fe.Sonatina.H.State} {vals : List Fe.Sonatina.H.Val}
      (hbody : ExecBody S I env is hs (.cont env₂ hs₂)) (ht : stepTerm I env₂ hs₂ tm = .ret vals) :
      RestRun S I f u tm env is hs (.ret vals hs₂)
  | halt {env₂ : HEnv} {hs₂ : Fe.Sonatina.H.State} {o : Fe.Sonatina.H.Outcome}
      (hbody : ExecBody S I env is hs (.cont env₂ hs₂)) (ht : stepTerm I env₂ hs₂ tm = .halt o) :
      RestRun S I f u tm env is hs (.halt o)
  | bodyHalt {o : Fe.Sonatina.H.Outcome} (hbody : ExecBody S I env is hs (.halt o)) :
      RestRun S I f u tm env is hs (.halt o)

section Run

variable {S : HSection} {I : ExecutionEnv} {f : HFunc} {u : Nat} {tm : HTerm} {env : HEnv} {is : List HStmt}
  {hs : Fe.Sonatina.H.State} {o : FOut}

/-- A run of blocks, from inside its first. -/
theorem RestRun.of_blocks {prev : Option Nat} {id : Nat} (h : ExecBlocks S I f env prev id hs o) :
    ∃ b env₁, f.block? id = some b ∧ Fe.Sonatina.H.enter S.module.structs env prev b = some env₁ ∧
      RestRun S I f id b.term env₁ b.body hs o := by
  cases h with
  | goto hb he hbody ht hr => exact ⟨_, _, hb, he, .goto hbody ht hr⟩
  | ret hb he hbody ht => exact ⟨_, _, hb, he, .ret hbody ht⟩
  | halt hb he hbody ht => exact ⟨_, _, hb, he, .halt hbody ht⟩
  | bodyHalt hb he hbody => exact ⟨_, _, hb, he, .bodyHalt hbody⟩

/-- At the terminator. -/
theorem RestRun.nil (h : RestRun S I f u tm env [] hs o) :
    (∃ dest, stepTerm I env hs tm = .goto dest ∧ ExecBlocks S I f env (some u) dest hs o) ∨
      (∃ vals, stepTerm I env hs tm = .ret vals ∧ o = .ret vals hs) ∨
      ∃ out, stepTerm I env hs tm = .halt out ∧ o = .halt out := by
  cases h with
  | goto hbody ht hr => cases hbody; exact .inl ⟨_, ht, hr⟩
  | ret hbody ht => cases hbody; exact .inr (.inl ⟨_, ht, rfl⟩)
  | halt hbody ht => cases hbody; exact .inr (.inr ⟨_, ht, rfl⟩)
  | bodyHalt hbody => cases hbody

/-- Instructions with no call taken off a run. -/
theorem RestRun.seg {seg : List HStmt} (hc : seg.all noCall = true) (h : RestRun S I f u tm env (seg ++ is) hs o) :
    (∃ env₁ hs₁, SegRun S I env seg hs (.cont env₁ hs₁) ∧ RestRun S I f u tm env₁ is hs₁ o) ∨
      ∃ out, o = .halt out ∧ SegRun S I env seg hs (.halt out) := by
  have hc' : ∀ i ∈ seg, ∀ g ops, i.inst ≠ .base (.call g ops) := fun i hi g ops he => by
    have := List.all_eq_true.mp hc i hi
    simp [noCall, he] at this
  cases h with
  | goto hbody ht hr =>
    rcases SegRun.of_execBody hc' hbody with ⟨env₁, hs₁, h1, h2⟩ | ⟨out, h1, -⟩
    · exact .inl ⟨env₁, hs₁, h1, .goto h2 ht hr⟩
    · cases h1
  | ret hbody ht =>
    rcases SegRun.of_execBody hc' hbody with ⟨env₁, hs₁, h1, h2⟩ | ⟨out, h1, -⟩
    · exact .inl ⟨env₁, hs₁, h1, .ret h2 ht⟩
    · cases h1
  | halt hbody ht =>
    rcases SegRun.of_execBody hc' hbody with ⟨env₁, hs₁, h1, h2⟩ | ⟨out, h1, -⟩
    · exact .inl ⟨env₁, hs₁, h1, .halt h2 ht⟩
    · cases h1
  | bodyHalt hbody =>
    rcases SegRun.of_execBody hc' hbody with ⟨env₁, hs₁, h1, h2⟩ | ⟨out, h1, h2⟩
    · exact .inl ⟨env₁, hs₁, h1, .bodyHalt h2⟩
    · cases h1
      exact .inr ⟨_, rfl, h2⟩

/-- A call taken off a body's run. -/
theorem execBody_call {i : HStmt} {g : String} {ops : List Fe.Sonatina.Operand} {o : BOut}
    (hi : i.inst = .base (.call g ops)) (h : ExecBody S I env (i :: is) hs o) :
    ∃ vs, ops.mapM (evalOp env) = some vs ∧
      ((∃ vals hs₁ env₁, ExecFunc S I g vs hs (.ret vals hs₁) ∧
          bindVals S.module.structs env i.dsts vals = some env₁ ∧ ExecBody S I env₁ is hs₁ o) ∨
        ∃ out, o = .halt out ∧ ExecFunc S I g vs hs (.halt out)) := by
  cases h with
  | step hi' hb hr => rw [hi] at hi'; simp [Fe.Sonatina.H.stepInst] at hi'
  | exit hi' => rw [hi] at hi'; simp [Fe.Sonatina.H.stepInst] at hi'
  | ub hi' => rw [hi] at hi'; simp [Fe.Sonatina.H.stepInst] at hi'
  | alloca h1 => rw [hi] at h1; cases h1
  | objAlloc h1 => rw [hi] at h1; cases h1
  | malloc h1 => rw [hi] at h1; cases h1
  | exhausted h1 => rw [hi] at h1; cases h1
  | call h1 h2 h3 h4 hr =>
    rw [hi] at h1
    cases h1
    exact ⟨_, h2, .inl ⟨_, _, _, h3, h4, hr⟩⟩
  | callHalt h1 h2 h3 =>
    rw [hi] at h1
    cases h1
    exact ⟨_, h2, .inr ⟨_, rfl, h3⟩⟩

/-- A call taken off a run. -/
theorem RestRun.call {i : HStmt} (hc : noCall i = false) (h : RestRun S I f u tm env (i :: is) hs o) :
    ∃ g ops vs, i.inst = .base (.call g ops) ∧ ops.mapM (evalOp env) = some vs ∧
      ((∃ vals hs₁ env₁, ExecFunc S I g vs hs (.ret vals hs₁) ∧
          bindVals S.module.structs env i.dsts vals = some env₁ ∧ RestRun S I f u tm env₁ is hs₁ o) ∨
        ∃ out, o = .halt out ∧ ExecFunc S I g vs hs (.halt out)) := by
  obtain ⟨g, ops, hi⟩ : ∃ g ops, i.inst = .base (.call g ops) := by
    unfold noCall at hc
    split at hc
    · next g ops h => exact ⟨g, ops, h⟩
    · cases hc
  cases h with
  | goto hbody ht hr =>
    obtain ⟨vs, h1, ⟨vals, hs₁, env₁, h2, h3, h4⟩ | ⟨out, h2, -⟩⟩ := execBody_call hi hbody
    · exact ⟨g, ops, vs, hi, h1, .inl ⟨vals, hs₁, env₁, h2, h3, .goto h4 ht hr⟩⟩
    · cases h2
  | ret hbody ht =>
    obtain ⟨vs, h1, ⟨vals, hs₁, env₁, h2, h3, h4⟩ | ⟨out, h2, -⟩⟩ := execBody_call hi hbody
    · exact ⟨g, ops, vs, hi, h1, .inl ⟨vals, hs₁, env₁, h2, h3, .ret h4 ht⟩⟩
    · cases h2
  | halt hbody ht =>
    obtain ⟨vs, h1, ⟨vals, hs₁, env₁, h2, h3, h4⟩ | ⟨out, h2, -⟩⟩ := execBody_call hi hbody
    · exact ⟨g, ops, vs, hi, h1, .inl ⟨vals, hs₁, env₁, h2, h3, .halt h4 ht⟩⟩
    · cases h2
  | bodyHalt hbody =>
    obtain ⟨vs, h1, ⟨vals, hs₁, env₁, h2, h3, h4⟩ | ⟨out, h2, h3⟩⟩ := execBody_call hi hbody
    · exact ⟨g, ops, vs, hi, h1, .inl ⟨vals, hs₁, env₁, h2, h3, .bodyHalt h4⟩⟩
    · cases h2
      exact ⟨g, ops, vs, hi, h1, .inr ⟨_, rfl, h3⟩⟩

theorem enter_noPhi {structs : List (String × List Fe.Sonatina.Ty)} {prev : Option Nat} {b : HBlock} {env₁ : HEnv}
    (hp : b.phis.isEmpty = true) (h : Fe.Sonatina.H.enter structs env prev b = some env₁) : env₁ = env := by
  rw [List.isEmpty_iff] at hp
  simp only [Fe.Sonatina.H.enter, hp, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    List.map_nil, bindVals, List.length_nil, BEq.rfl, List.zip_nil_left, List.all_nil, Bool.and_self, if_true,
    List.foldl_nil, Option.some.injEq] at h
  exact h.symm

end Run

/-! ## The phis of a block -/

/-- The facts after the phis of a block entered from `u`. -/
theorem HFacts.enter {β : List Nat} {F : AbsU} {G : W} {env env₁ : HEnv} {hs : Fe.Sonatina.H.State}
    (hf : HFacts β F G env hs) {u : Nat} {bU : HBlock} {vals : List (Nat × AVal)}
    (hp : phiFacts F u bU.phis F.vals = some vals) {structs : List (String × List Fe.Sonatina.Ty)}
    (he : Fe.Sonatina.H.enter structs env (some u) bU = some env₁) : HFacts β { F with vals } G env₁ hs := by
  simp only [Fe.Sonatina.H.enter, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at he
  obtain ⟨xs, hxs, hb⟩ := he
  unfold bindVals at hb
  split at hb
  swap; · cases hb
  simp only [Option.some.injEq] at hb
  subst hb
  refine ⟨hf.len, hf.inj, hf.lt, ?_, hf.blks⟩
  have key : ∀ (ps : List Fe.Sonatina.Phi) (xs : List Fe.Sonatina.H.Val) (acc : List (Nat × AVal)) (env' : HEnv)
      (vals : List (Nat × AVal)),
      (ps.mapM fun phi => ((phi.incoming.find? (·.2 == u)).bind fun x => Fe.Sonatina.H.evalOp env x.1)) = some xs →
      phiFacts F u ps acc = some vals →
      (∀ k v, acc.lookup k = some v → ∃ h, env'[k]? = some h ∧ AHolds β v h) →
      ∀ k v, vals.lookup k = some v →
        ∃ h, (((ps.map fun phi => (phi.dst, phi.ty)).zip xs).foldl (fun env (d, v) => env.insert d.1 v) env')[k]? =
          some h ∧ AHolds β v h := by
    intro ps
    induction ps with
    | nil =>
      intro xs acc env' vals _ h1 h2
      simp only [phiFacts, Option.some.injEq] at h1
      subst h1
      simpa using h2
    | cons p ps ih =>
      intro xs acc env' vals h0 h1 h2
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h0
      obtain ⟨x, ⟨q, hq, hx⟩, xs, hxs, rfl⟩ := h0
      simp only [phiFacts, hq] at h1
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      refine ih xs _ _ vals hxs h1 fun k v hk => ?_
      simp only [List.lookup_cons] at hk
      by_cases hkd : k = p.dst
      · subst hkd
        simp only [beq_self_eq_true, Option.some.injEq] at hk
        subst hk
        exact ⟨x, by simp, hf.evalOp hx⟩
      · rw [beq_false_of_ne hkd] at hk
        obtain ⟨y, hy, hay⟩ := h2 k v hk
        exact ⟨y, by rw [Std.TreeMap.getElem?_insert]; simp [Ne.symm hkd, hy], hay⟩
  exact key bU.phis xs F.vals env vals (by simpa [Option.bind_eq_bind] using hxs) hp hf.vals

theorem deadEdge_sound {β : List Nat} {F : AbsU} {G : W} {env : HEnv} {hs : Fe.Sonatina.H.State}
    (hf : HFacts β F G env hs) {tm : HTerm} {d dest : Nat} {I : ExecutionEnv} (hd : deadEdge F tm d = true)
    (ht : stepTerm I env hs tm = .goto dest) : dest ≠ d := by
  unfold deadEdge at hd
  split at hd
  swap; · cases hd
  next o nz z =>
  simp only [stepTerm] at ht
  cases ho : evalOp env o with
  | none => rw [ho] at ht; cases ht
  | some x =>
    rw [ho] at ht
    have hx := hf.evalOp ho
    have key : ∀ {n k : Nat}, F.op o = .int n k → dest = if k != 0 then nz else z := by
      intro n k hk
      rw [hk] at hx
      cases x <;> simp only [AHolds] at hx
      obtain ⟨rfl, rfl⟩ := hx
      simp only [Fe.Sonatina.H.Val.isScalar, if_true, Fe.Sonatina.H.TRes.goto.injEq, Fe.Sonatina.H.State.word] at ht
      exact ht.symm
    split at hd
    · next k hk => rw [key hk]; simpa using Ne.symm (by simpa using hd)
    · next k hk => rw [key hk]; simpa using Ne.symm (by simpa using hd)
    · cases hd

/-! ## A statement with no call -/

section Seg

variable {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection} {C : HCtx}
  {base : Nat} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame} {env : HEnv}
  {hs : Fe.Sonatina.H.State} {β : List Nat} {F F' : AbsU} {a a' : Abs} {blk : Block} {st : Statement}
  {seg : List HStmt} {τ : List (Nat × Class)} {o : BOut}

theorem HFacts.one {i : HStmt} {env' : HEnv} {hs' : Fe.Sonatina.H.State} (hf : HFacts β F G env hs)
    (hrun : InstRun S I env hs i (.cont env' hs')) (h : factsStep S.module.structs F i = some F') :
    HFacts β F' G env' hs' := factsStep_sound hf hrun (W.le_refl G) h

/-- The rules of the statements that read no raw memory, with the facts beside them. -/
theorem stmtFacts_sound (ha : stmtNonWalkOk [] C.P C.fns C.b C.r a st seg S.module.structs = some a')
    (hF : factsSteps S.module.structs F seg = some F') (hinv : Inv G s base C.P C.b C.r fr env a)
    (hf : HFacts β F G env hs) (hat : AtStmt fr blk st) (hrel : StRel G s w hs) (hrun : SegRun S I env seg hs o) :
    SimH C.P (specHost regionLen creations) I base C.b C.r rest G s w fr a' 1 β F' o := by
  match seg, ha, hF, hrun with
  | [], ha, hF, hrun =>
    cases hrun
    cases hF
    obtain ⟨G', s', w', fr', h1, h2, h3, h4, h5, h6, h7⟩ := stmt0_sound (rest := rest)
      (host := specHost regionLen creations) (I := I) (hok := by unfold stmtOkB; rw [ha]) hinv hat hrel
    exact ⟨G', s', w', fr', β, h1, h2, h3, h4, h5, h6, h7, List.prefix_refl β,
      hf.mono h1 (Nat.le_refl _) fun _ _ => rfl⟩
  | [i], ha, hF, hrun =>
    simp only [factsSteps, Option.bind_eq_some_iff, Option.some.injEq] at hF
    obtain ⟨F₂, hF₂, rfl⟩ := hF
    exact (stmt1_sound ha hinv hat hrel hrun.one).heap hf hrun.one hF₂
  | [i1, i2], ha, hF, hrun =>
    simp only [factsSteps, Option.bind_eq_some_iff, Option.some.injEq] at hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := hF
    cases hrun with
    | halt h => exact (stmt2_noHalt ha hinv hrel h).elim
    | cons h hr =>
      obtain ⟨rfl, hcases⟩ := stmt2_cont ha hinv hrel h
      have hf₁ := hf.one h hF₁
      rcases hcases with ⟨h2, rfl, rfl, rfl, rfl, hv, hi⟩ | ⟨h2, rfl, rfl, rfl, rfl, hv, hi⟩ |
        ⟨h2, rfl, rfl, rfl, rfl, hv, hi⟩
      · exact (HeadOp2.step hi hv hat hrel hr.one).heap hf₁ hr.one hF₂
      · exact (HeadSlot2.step hi hv hat hrel hr.one).heap hf₁ hr.one hF₂
      · exact (HeadObj2.step hi hv hat hrel hr.one).heap hf₁ hr.one hF₂
  | _ :: _ :: _ :: _, ha, _, _ => simp [stmtNonWalkOk] at ha

/-- `SimH` of a statement `segOk` accepts. -/
theorem segOk_sound (hU : C.U = S.module) (hok : segOk C a F τ st seg = some (a', F'))
    (hinv : Inv G s base C.P C.b C.r fr env a) (hf : HFacts β F G env hs) (hτ : Typed β G τ)
    (hat : AtStmt fr blk st) (hrel : StRel G s w hs)
    (hbd : 0 < C.budget → G.req0 + C.budget < Fe.Sonatina.H.heapBudget) (hrun : SegRun S I env seg hs o) :
    SimH C.P (specHost regionLen creations) I base C.b C.r rest G s w fr a' 1 β F' o := by
  unfold segOk at hok
  rw [hU] at hok
  split at hok
  swap; · cases hok
  split at hok
  · next x hx => cases hok; exact heapOk_sound hx hinv hf hat hrel hbd hrun
  split at hok
  · next x hx => cases hok; exact objHeapOk_sound hx hinv hf hτ hat hrel hrun
  have key : ∀ {x : Option (Abs × AbsU)}, (x = match stmtNonWalkOk [] C.P C.fns C.b C.r a st seg S.module.structs,
        factsSteps S.module.structs F seg with
      | some a', some F' => some (a', F')
      | _, _ => none) → x = some (a', F') →
      SimH C.P (specHost regionLen creations) I base C.b C.r rest G s w fr a' 1 β F' o := by
    intro x hx he
    subst hx
    split at he
    · next a₁ F₁ ha hF => cases he; exact stmtFacts_sound ha hF hinv hf hat hrel hrun
    · cases he
  cases seg with
  | nil =>
    cases ha : aliasOk C.P C.b C.r a st with
    | some a₁ =>
      rw [ha] at hok
      cases hok
      cases hrun
      exact aliasOk_sound ha hinv hf hat hrel
    | none =>
      rw [ha] at hok
      exact key rfl hok
  | cons i is => exact key rfl hok

end Seg

/-! ## Terminators -/

section Term

variable {I : ExecutionEnv} {env : HEnv} {hs : Fe.Sonatina.H.State} {tm : HTerm}

theorem stepTerm_ret_vals {vals : List Fe.Sonatina.H.Val} (h : stepTerm I env hs tm = .ret vals) :
    ∃ vs, tm = .base (.ret vs) ∧ vs.mapM (evalOp env) = some vals := by
  obtain ⟨vs, rfl⟩ := stepTerm_ret h
  refine ⟨vs, rfl, ?_⟩
  simp only [stepTerm] at h
  split at h
  · next hv => cases h; exact hv
  · cases h

theorem haltTerm_halts (hh : haltTerm tm = true) : (∀ dest, stepTerm I env hs tm ≠ .goto dest) ∧
    ∀ vals, stepTerm I env hs tm ≠ .ret vals := by
  refine ⟨fun dest h => ?_, fun vals h => ?_⟩
  · unfold haltTerm at hh
    split at hh
    all_goals first | cases hh | skip
    all_goals
      simp only [stepTerm] at h
      repeat' (split at h)
      all_goals cases h
  · obtain ⟨vs, rfl⟩ := stepTerm_ret h
    simp [haltTerm] at hh

end Term

/-! ## A checked operation and its edge -/

section Split

variable {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W} {s : InterpState}
  {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {blk : Block} {rest : List Frame} {w : World}
  {hs : Fe.Sonatina.H.State} {o : BOut} {a a' : Abs} {st : Statement} {i : HStmt} {u d : Nat} {tm : HTerm}
  {k : SplitKind}

/-- A checked operation that ends a U block: U goes to a helper block, where the spec's check fails, or on. -/
theorem splitChecked_sound (hok : splitCheckedOk P b r ⟨u, [], [], tm⟩ d a st i = some (k, a'))
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) :
    (∀ out, o = .halt out → False) ∧ ∀ env' hs', o = .cont env' hs' → StRel G s w hs' ∧
      (∀ dest, stepTerm I env' hs' tm = .goto dest →
        (∃ hk, r.helpers.lookup dest = some hk ∧ HelperExit P host I ⟨fr :: rest⟩ s w hk) ∨
        (dest = d ∧ ∃ fr', Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧ fr'.block = fr.block ∧
          fr'.stmt = fr.stmt + 1 ∧ Inv G s base P b r fr' env' a')) ∧
      (∀ vals, stepTerm I env' hs' tm ≠ .ret vals) ∧ ∀ out, stepTerm I env' hs' tm ≠ .halt out := by
  let stg : SplitStage := ⟨u, ⟨u, [], [], tm⟩, 0, a, [], a, st, k, d, 0, a'⟩
  obtain ⟨⟨op, oop, bits, sg, x, y, ox, oy, v, z, ovf, zt, ovft, panicU, rfl⟩, hti⟩ :
      (∃ op oop bits sg x y ox oy v z ovf zt ovft panicU,
        k = .checkedArith op oop bits sg x y ox oy v z ovf zt ovft panicU) ∧ stg.tailInst = i := by
    unfold splitCheckedOk at hok
    split at hok
    swap; · cases hok
    simp only [Option.bind_eq_some_iff] at hok
    obtain ⟨info, -, ⟨bits, sg⟩, -, hok⟩ := hok
    split at hok
    swap; · cases hok
    split at hok
    swap; · cases hok
    simp only [Option.some.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, -⟩ := hok
    exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩, rfl⟩
  have h := splitTail_step (host := host) (rest := rest) (stg := stg) (S := S) (I := I) (o := o) (hs := hs)
    (by subst hti; exact hok) rfl hinv hat hrel (by rw [hti]; exact hrun)
  refine ⟨h.1, fun env' hs' ho => ?_⟩
  obtain ⟨h1, -, h2, h3, h4⟩ := h.2 env' hs' ho
  exact ⟨h1, h2, h3, h4⟩

end Split

/-! ## The walk -/

/-- Where a walk stands, of a run from the machine `c₀` in `s₀`, `w₀` and the ghost world `G₀`, whose blocks known from
    the start are `β₁`'s. -/
structure WalkAt (C : HCtx) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (rest : List Frame) (c₀ : Machine)
    (s₀ : InterpState) (w₀ : World) (G₀ : W) (base : Nat) (β₁ : List Nat) (a : Abs) (F : AbsU)
    (τ : List (Nat × Class)) (β : List Nat) (G : W) (s : InterpState) (w : World) (fr : Frame) (env : HEnv)
    (hs : Fe.Sonatina.H.State) : Prop where
  steps : Steps C.P host I c₀ s₀ w₀ ⟨fr :: rest⟩ s w
  le : G₀ ≤ G
  keep : CellsKeep base s₀ s G₀ G
  pre : β₁ <+: β
  inv : Inv G s base C.P C.b C.r fr env a
  facts : HFacts β F G env hs
  typed : Typed β G τ
  rel : StRel G s w hs

/-- What a run of a function gives, from its frame on. -/
def WalkPost (C : HCtx) (sp : HSpec) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (rest : List Frame)
    (c₀ : Machine) (s₀ : InterpState) (w₀ : World) (G₀ : W) (base : Nat) (β₀ : List Nat) : FOut → Prop
  | .ret vals hs' => ∃ G' s' w' fr' v, Steps C.P host I c₀ s₀ w₀ ⟨fr' :: rest⟩ s' w' ∧ AtReturn fr' v ∧ G₀ ≤ G' ∧
      G'.spent ≤ sp.budget ∧ CellsKeep base s₀ s' G₀ G' ∧ ValRel G' s' C.r.ret v vals.head? ∧ StRel G' s' w' hs' ∧
      ∃ p β', sp.post = some p ∧ β₀ <+: β' ∧ HFacts β' { blks := p.blks } G' {} hs' ∧ AHoldsAll β' [p.ret] vals
  | .halt out => QuietB rest → ∃ e, (∃ m s' w', Steps C.P host I c₀ s₀ w₀ m s' w' ∧ StepExits C.P host I m s' w' e) ∧
      OutMatches out e

section Walk

variable {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection} {C : HCtx}
  {sp : HSpec} {rest : List Frame} {c₀ : Machine} {s₀ : InterpState} {w₀ : World} {G₀ : W} {base : Nat}
  {β₀ β₁ : List Nat} {a a' : Abs} {F F' : AbsU} {τ : List (Nat × Class)} {β : List Nat} {G : W} {s : InterpState}
  {w : World} {fr : Frame} {env : HEnv} {hs : Fe.Sonatina.H.State} {o : FOut}

local notation "specH" => specHost regionLen creations

theorem WalkAt.next (h : WalkAt C specH I rest c₀ s₀ w₀ G₀ base β₁ a F τ β G s w fr env hs) {env' : HEnv}
    {hs' : Fe.Sonatina.H.State} (hs : SimH C.P specH I base C.b C.r rest G s w fr a' 1 β F' (.cont env' hs')) :
    ∃ G' s' w' fr' β', fr'.block = fr.block ∧ fr'.stmt = fr.stmt + 1 ∧
      WalkAt C specH I rest c₀ s₀ w₀ G₀ base β₁ a' F' τ β' G' s' w' fr' env' hs' := by
  obtain ⟨G', s', w', fr', β', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hs
  exact ⟨G', s', w', fr', β', h4, h5, h.steps.trans h3, W.le_trans h.le h1, h.keep.trans h2 h.le.2.2.2.1,
    h.pre.trans h8, h6, h9, h.typed.mono h8 h1, h7⟩

/-- An exit after the steps done. -/
theorem WalkAt.exit (h : WalkAt C specH I rest c₀ s₀ w₀ G₀ base β₁ a F τ β G s w fr env hs)
    {out : Fe.Sonatina.H.Outcome}
    (hx : ∃ e, (∃ m s' w', Steps C.P specH I ⟨fr :: rest⟩ s w m s' w' ∧ StepExits C.P specH I m s' w' e) ∧
      OutMatches out e) : WalkPost C sp specH I rest c₀ s₀ w₀ G₀ base β₀ (.halt out) := by
  intro _
  obtain ⟨e, ⟨m, s', w', h1, h2⟩, h3⟩ := hx
  exact ⟨e, ⟨m, s', w', h.steps.trans h1, h2⟩, h3⟩

theorem WalkAt.budget (h : WalkAt C specH I rest c₀ s₀ w₀ G₀ base β₁ a F τ β G s w fr env hs)
    (hbd : 0 < C.budget → G₀.req0 + C.budget < Fe.Sonatina.H.heapBudget) :
    0 < C.budget → G.req0 + C.budget < Fe.Sonatina.H.heapBudget := by
  rw [h.le.2.2.2.2.1]
  exact hbd

theorem WalkAt.frozen (h : WalkAt C specH I rest c₀ s₀ w₀ G₀ base β₁ a F τ β G s w fr env hs)
    (hfz : ∀ id ∈ G₀.frozen, id < base) : ∀ id ∈ G.frozen, id < s.cells.size := by
  rw [h.le.2.2.2.1]
  exact fun id hm => Nat.lt_of_lt_of_le (hfz id hm) h.inv.baseLe

/-- What a return gives of the variant. -/
theorem retOk_sound {o' : Option Fe.Sonatina.Operand} (hok : retOk sp a F o' = true) (hf : HFacts β F G env hs)
    (hβ : β₀ <+: β) (hl : β₀.length = sp.pre.length) {vals : List Fe.Sonatina.H.Val}
    (hv : AHoldsAll β [(o'.map F.op).getD .top] vals) : a.spent ≤ sp.budget ∧
      ∃ p β', sp.post = some p ∧ β₀ <+: β' ∧ HFacts β' { blks := p.blks } G {} hs ∧ AHoldsAll β' [p.ret] vals := by
  unfold retOk at hok
  split at hok
  · cases hok
  next p hp =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨h1, h2⟩, h3⟩ := hok
  generalize ((F.number (List.range sp.pre.length) [(o'.map F.op).getD .top]).2.2.take p.blks.length) = γ at h2 h3
  obtain ⟨β', hγ, hl', hf', hv'⟩ := hf.sub h3 hv
  refine ⟨h1, p, β', hp, ?_, hf', hv'⟩
  rw [List.prefix_iff_getElem?]
  intro i hi
  have hg : γ[i]? = some i := by
    have h4 : (γ.take sp.pre.length)[i]? = some i := by
      rw [h2, List.getElem?_range (by omega)]
    rw [List.getElem?_take] at h4
    split at h4
    · exact h4
    · cases h4
  obtain ⟨blk, h5, h6⟩ := hγ i i hg
  obtain ⟨δ, rfl⟩ := hβ
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at h5
  rw [h6, ← h5]

theorem targetOf_some {t : Successor} {d : Nat} {bt : BlockSh} (h : targetOf C a t d = some bt) :
    C.b.blocks[bt.n]? = some bt.blkN ∧ C.f.block? bt.u = some bt.bU ∧ headAbs bt = bt.base := by
  unfold targetOf at h
  split at h
  · next bN bU h1 h2 => cases h; exact ⟨h1, h2, rfl⟩
  · cases h

/-- **The walk is sound**: a run of the blocks from where the walk stands is the spec's, and gives the variant's
    facts. -/
theorem walk_sound (hU : C.U = S.module) (hspecs : ∀ sp ∈ C.specs, SpecHolds C.P S C.fns regionLen creations I sp)
    (hhelp : helpersOk C.f C.r.helpers = true) (hbd : 0 < C.budget → G₀.req0 + C.budget < Fe.Sonatina.H.heapBudget)
    (hfz : ∀ id ∈ G₀.frozen, id < base) (hβ : β₀ <+: β₁) (hl : β₀.length = sp.pre.length) :
    ∀ (fuel : Nat) {n : BlockId} {bN : Block} {k u : Nat}
      {tm : HTerm} {is : List HStmt} {a : Abs} {F : AbsU} {β : List Nat} {G : W} {s : InterpState} {w : World}
      {fr : Frame} {env : HEnv} {hs : Fe.Sonatina.H.State} {o : FOut},
      walk C sp fuel n bN k u tm is a F τ = true → C.b.blocks[n]? = some bN → fr.block = n → fr.stmt = k →
      WalkAt C specH I rest c₀ s₀ w₀ G₀ base β₁ a F τ β G s w fr env hs → RestRun S I C.f u tm env is hs o →
      WalkPost C sp specH I rest c₀ s₀ w₀ G₀ base β₀ o
  | 0, n, bN, k, u, tm, is, a, F, β, G, s, w, fr, env, hs, o, hok, _, _, _, _, _ => by simp [walk] at hok
  | fuel + 1, n, bN, k, u, tm, is, a, F, β, G, s, w, fr, env, hs, o, hok, hbN, hn, hk, hw, hrun => by
    have ih := @walk_sound hU hspecs hhelp hbd hfz hβ hl fuel
    subst hn hk
    rw [walk.eq_def] at hok
    dsimp only at hok
    generalize C.hint fr.block u bN.statements[fr.stmt]? = h at hok
    obtain ⟨u', len⟩ := h
    dsimp only at hok
    split at hok
    · -- U goes on in another block
      next hc =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
      obtain ⟨rfl, -⟩ := hc
      split at hok
      swap; · cases hok
      next d =>
      split at hok
      swap; · cases hok
      next bU hbU =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hphi, -⟩, hok⟩ := hok
      rcases hrun.nil with ⟨dest, h1, h2⟩ | ⟨vals, h1, -⟩ | ⟨out, h1, -⟩
      · cases h1
        obtain ⟨b, env₁, hb, he, hr⟩ := RestRun.of_blocks h2
        rw [hbU] at hb
        cases hb
        cases enter_noPhi hphi he
        exact ih hok hbN rfl rfl hw hr
      · cases h1
      · cases h1
    split at hok
    · -- a statement
      next st hst =>
      have hat : AtStmt fr bN st := hw.inv.atStmt hbN hst
      have hfz' := hw.frozen hfz
      have hbd' := hw.budget hbd
      -- a statement with no call, and what follows
      have hseg : ∀ {seg is' : List HStmt} {x : Abs × AbsU}, is = seg ++ is' → segOk C a F τ st seg = some x →
          walk C sp fuel fr.block bN (fr.stmt + 1) u tm is' x.1 x.2 τ = true →
          WalkPost C sp specH I rest c₀ s₀ w₀ G₀ base β₀ o := by
        intro seg is' x his hso hgo
        subst his
        have hnc : seg.all noCall = true := by
          unfold segOk at hso
          split at hso
          · assumption
          · cases hso
        rcases hrun.seg hnc with ⟨env₁, hs₁, h1, h2⟩ | ⟨out, rfl, h1⟩
        · obtain ⟨G', s', w', fr', β', h3, h4, h5⟩ :=
            hw.next (segOk_sound hU hso hw.inv hw.facts hw.typed hat hw.rel hbd' h1)
          exact ih (h3 ▸ h4 ▸ hgo) (h3 ▸ hbN) rfl rfl h5 h2
        · exact hw.exit (segOk_sound hU hso hw.inv hw.facts hw.typed hat hw.rel hbd' h1)
      split at hok
      · -- the last statement halts
        next hc =>
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc
        obtain ⟨⟨rfl, hh⟩, hkk⟩ := hc
        rcases hrun.nil with ⟨dest, h1, -⟩ | ⟨vals, h1, -⟩ | ⟨out, h1, rfl⟩
        · exact absurd h1 ((haltTerm_halts hh).1 dest)
        · exact absurd h1 ((haltTerm_halts hh).2 vals)
        · intro hq
          refine hw.exit (sp := sp) (β₀ := β₀) ?_ hq
          rw [Bool.or_eq_true] at hok
          rcases hok with hok | hok
          · exact heapHaltOk_sound hok hw.inv hw.facts hat hw.rel hq h1
          · rw [hU] at hok
            exact term_haltB (bs := endSh fr.block bN u tm a) hok .nil h1 hw.inv hbN
              (by simp [endSh, Function.comp_def]) (by simpa [endSh] using hkk) hq hw.rel
      split at hok
      · -- one instruction
        next i htk =>
        have his : is = [i] ++ is.drop len := by
          rw [← htk]
          exact (List.take_append_drop len is).symm
        split at hok
        · next hnc =>
          split at hok
          · -- before a branch
            next _ _ d i' _ _ =>
            obtain rfl : i' = i := by simpa using congrArg List.head? his
            split at hok
            swap; · cases hok
            next bU hbU =>
            split at hok
            · -- a checked operation
              next k' a' F' hsplit hF =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hok
              obtain ⟨⟨hphi, -⟩, hok⟩ := hok
              rcases RestRun.seg (seg := [i']) (is := []) (by simpa using hnc) (by simpa using hrun) with
                ⟨env₁, hs₁, h1, h2⟩ | ⟨out, rfl, h1⟩
              · obtain ⟨h3, h4, h5, h6⟩ := (splitChecked_sound (host := specH) (rest := rest) hsplit hw.inv hat hw.rel
                  h1.one).2 env₁ hs₁ rfl
                rcases h2.nil with ⟨dest, h7, h8⟩ | ⟨vals, h7, -⟩ | ⟨out, h7, -⟩
                · obtain ⟨b, env₂, hb, he, hr⟩ := RestRun.of_blocks h8
                  rcases h4 dest h7 with ⟨hk, hlk, hx⟩ | ⟨rfl, fr', h9, h10, h11, h12⟩
                  · obtain ⟨bH, hbH, hp, hbody, hht⟩ := helpersOk_lookup hhelp hlk
                    rw [hb] at hbH
                    cases hbH
                    rw [hbody] at hr
                    obtain ⟨out, h13, h14⟩ := helper_stepTerm (I := I) (env := env₂) (hs := hs₁) hht
                    rcases hr.nil with ⟨_, h15, -⟩ | ⟨_, h15, -⟩ | ⟨out', h15, rfl⟩
                    · rw [h13] at h15; cases h15
                    · rw [h13] at h15; cases h15
                    · rw [h13] at h15
                      cases h15
                      exact hw.exit ⟨_, ⟨_, _, _, .refl _ _ _, hx⟩, h14⟩
                  · rw [hbU] at hb
                    cases hb
                    cases enter_noPhi hphi he
                    rw [hU] at hF
                    exact ih (h10 ▸ h11 ▸ hok) (h10 ▸ hbN) rfl rfl
                      ⟨hw.steps.trans h9, hw.le, hw.keep, hw.pre, h12, hw.facts.one h1.one hF, hw.typed, h3⟩ hr
                · exact absurd h7 (h5 vals)
                · exact absurd h7 (h6 out)
              · exact ((splitChecked_sound (host := specH) (rest := rest) hsplit hw.inv hat hw.rel h1.one).1 out
                  rfl).elim
            · split at hok
              · next a' F' hso => exact hseg (x := (a', F')) (is' := []) rfl hso hok
              · cases hok
          · split at hok
            · next a' F' hso => exact hseg (x := (a', F')) his hso hok
            · cases hok
        · -- a call
          next hnc =>
          rw [his] at hrun
          obtain ⟨g, ops, vs, hi, hvs, hr⟩ := RestRun.call (is := is.drop len) (by simpa using hnc) hrun
          split at hok
          · next a' F' hco =>
            rcases hr with ⟨vals, hs₁, env₁, h1, h2, h3⟩ | ⟨out, rfl, h1⟩
            · obtain ⟨a₂, F₂, he, h4⟩ := callH_ret (rest := rest) hco hspecs hw.inv hw.facts hw.typed hat hw.rel hfz'
                hbd' hi hvs h1 h2
              cases he
              obtain ⟨G', s', w', fr', β', h5, h6, h7⟩ := hw.next h4
              exact ih (h5 ▸ h6 ▸ hok) (h5 ▸ hbN) rfl rfl h7 h3
            · intro hq
              exact hw.exit (sp := sp) (β₀ := β₀)
                (callH_halt hco hspecs hw.inv hw.facts hw.typed hat hw.rel hfz' hbd' hi hvs h1 hq) hq
          · next hco =>
            rcases hr with ⟨vals, hs₁, env₁, h1, h2, h3⟩ | ⟨out, rfl, h1⟩
            · obtain ⟨a₂, F₂, he, -⟩ := callH_ret (rest := rest) hco hspecs hw.inv hw.facts hw.typed hat hw.rel hfz'
                hbd' hi hvs h1 h2
              cases he
            · intro hq
              exact hw.exit (sp := sp) (β₀ := β₀)
                (callH_halt hco hspecs hw.inv hw.facts hw.typed hat hw.rel hfz' hbd' hi hvs h1 hq) hq
          · cases hok
      · -- no instruction, or several
        split at hok
        · next a' F' hso =>
          exact hseg (x := (a', F')) (List.take_append_drop len is).symm hso hok
        · cases hok
    · -- the terminator
      next hst =>
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hok
      obtain ⟨⟨rfl, hkk⟩, hterm, hok⟩ := hok
      generalize hblks : ((succsOf bN tm).filterMap fun (t, d) => targetOf C a t d) = blks at hterm hok
      have hmem : ∀ bt ∈ blks, ∃ t d, targetOf C a t d = some bt := by
        intro bt hbt
        rw [← hblks, List.mem_filterMap] at hbt
        obtain ⟨⟨t, d⟩, -, h⟩ := hbt
        exact ⟨t, d, h⟩
      rcases hrun.nil with ⟨dest, h1, h2⟩ | ⟨vals, h1, rfl⟩ | ⟨out, h1, rfl⟩
      · -- an edge
        have hall : blks.all (fun bt => blockPhisOk C.b C.r bt.n bt.u bt.blkN bt.bU bt.base &&
            (deadEdge F tm bt.u || match phiFacts F u bt.bU.phis F.vals with
              | some vals => walk C sp fuel bt.n bt.blkN 0 bt.u bt.bU.term bt.bU.body bt.base { F with vals } τ
              | none => false)) = true := by
          split at hok
          · simp only [stepTerm] at h1
            split at h1 <;> cases h1
          · exact hok
        rw [List.all_eq_true] at hall
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hall
        have hatT : AtTerm fr bN := ⟨hw.inv.body ▸ hw.inv.flags, by rw [hw.inv.body]; exact hbN, hst, hw.inv.work⟩
        obtain ⟨bt, hbt, fr', rfl, h3, h4, h5, h6⟩ := term_goto (host := specH) (rest := rest) (s := s) (w := w)
          (bs := endSh fr.block bN u tm a) hterm
          (fun bt hbt => ⟨by obtain ⟨t, d, h⟩ := hmem bt hbt; exact (targetOf_some h).1, (hall bt hbt).1⟩)
          hatT hw.inv h1
        obtain ⟨t, d, ht⟩ := hmem bt hbt
        obtain ⟨h7, h8, h9⟩ := targetOf_some ht
        obtain ⟨b, env₁, hb, he, hr⟩ := RestRun.of_blocks h2
        rw [h8] at hb
        cases hb
        rcases (hall bt hbt).2 with hd | hgo
        · exact absurd rfl (deadEdge_sound hw.facts hd h1)
        · split at hgo
          swap; · cases hgo
          next vals hvals =>
          exact ih (h3 ▸ h4 ▸ hgo) (h3 ▸ h7) rfl rfl
            ⟨hw.steps.trans (.single h5), hw.le, hw.keep, hw.pre, h9 ▸ h6 _ _ he, hw.facts.enter hvals he, hw.typed,
              hw.rel⟩ hr
      · -- a return
        obtain ⟨vs, rfl, hvs⟩ := stepTerm_ret_vals h1
        obtain ⟨v, h2, h3⟩ := term_sound (term_ret hterm h1) hw.inv hbN hst h1
        have hv : AHoldsAll β [((vs.head?).map F.op).getD .top] vals := by
          have := hw.facts.evalOps hvs
          cases vs with
          | nil =>
            cases hvs
            simp [AHoldsAll]
          | cons o' vs =>
            cases vals with
            | nil => simp [AHoldsAll]
            | cons x vals =>
              simp only [List.map_cons, AHoldsAll] at this
              simp only [List.head?_cons, Option.map_some, Option.getD_some, AHoldsAll, and_true]
              exact this.1
        obtain ⟨h4, p, β', h5, h6, h7, h8⟩ := retOk_sound hok hw.facts (hβ.trans hw.pre) hl hv
        exact ⟨G, s, w, fr, v, hw.steps, h2, hw.le, Nat.le_trans hw.inv.spent h4, hw.keep, h3, hw.rel, p, β', h5, h6,
          h7, h8⟩
      · -- a halt
        intro hq
        rw [hU] at hterm
        exact hw.exit (sp := sp) (β₀ := β₀) (term_haltB (bs := endSh fr.block bN u tm a) hterm .nil h1 hw.inv hbN
          (by simp [endSh, Function.comp_def]) (by simpa [endSh] using hkk) hq hw.rel) hq

end Walk

end Fe.Link2
