import Fe.Sonatina.Link2.HeapSim
import Fe.Sonatina.Link2.Blocks

/-!
# Halts with bytes of the heap

`Revert` and `ReturnData` against U's `evm_revert` and `evm_return` of the same range, where the facts say the range
lies in one heap block and is written (`heapHaltOk`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HEnv HSection IRes BOut stepInst bindVals evalOp evmH MByte align32 heapBudget
  ExecBody)

section Sound

variable {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection}
  {base : Nat} {b : Body} {r : FnRec} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame}
  {env : HEnv} {hs : Fe.Sonatina.H.State} {β : List Nat} {F F' : AbsU} {a a' : Abs} {blk : Block}
  {id : Nat} {v : ValueId} {sp : String} {g : FuncId} {args : Array Fe.IR.Operand} {o : BOut}
  {bn : Fe.IR.Builtin} {ps : Array TypeId} {res : TypeId} {tyArgs : Array TypeId} {fn : Func}

/-! ## Halts with bytes of the heap -/

/-- The halt of a successful return of heap bytes, through quiet caller frames. -/
theorem steps_unwindMem {p n : Nat} {cr : List (String × ByteArray)} {fr : Frame} {rest : List Frame}
    (hq : QuietB rest) (hb : (fr.body.blocks[fr.block]?).isSome = true) :
    ∃ m, Steps P (specHost regionLen cr) I ⟨{ fr with work := [.unwind (.inl (p, n)) none] } :: rest⟩ s w m s w ∧
      StepExits P (specHost regionLen cr) I m s w (.stop (w.memory.readWithPadding p n) w) := by
  obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.mp hb
  cases rest with
  | nil =>
    refine ⟨_, .refl _ _ _, ?_⟩
    unfold StepExits
    simp only [Sem.step, hblk, expectSome_some, pure_bind, stepWork, halt]
    rfl
  | cons c rest =>
    obtain ⟨-, hcc, hcb⟩ := hq c List.mem_cons_self
    obtain ⟨cblk, hcblk⟩ := Option.isSome_iff_exists.mp hcb
    obtain ⟨m, hst, hx⟩ := steps_unwindB P (specHost regionLen cr) I (data := w.memory.readWithPadding p n) (s := s)
      (w := w) (rest := rest) (fr := { c with pending := none }) (fun c' hc' => hq c' (List.mem_cons_of_mem _ hc')) hcb
    refine ⟨m, .step ?_ (.step (stepTo_storeBacksNil P (specHost regionLen cr) I
      (fr := { c with work := [.storeBacks [], .unwind (.inr (w.memory.readWithPadding p n)) none], pending := none })
      (items := [.unwind (.inr (w.memory.readWithPadding p n)) none]) hcblk) hst), hx⟩
    unfold StepTo
    simp only [Sem.step, hblk, expectSome_some, pure_bind, stepWork, heldCopies_empty c hcc]
    rfl

/-- The call of `ReturnData` starts the unwind. -/
theorem stepTo_returnData {argv : Array Value} {p n : Nat} (hat : AtStmt fr blk ⟨id, .define v (.call sp g args #[])⟩)
    (hargs : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv)
    (hfn : P.funcs[g]? = some fn) (hk : fn.kind = .intrinsic (.builtin .ReturnData) ps res tyArgs)
    (hw : WordArgs P ps argv [p, n]) (hc : frameCopies fr = #[]) (hq : QuietB rest) :
    StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.storeBacks [], .unwind (.inl (p, n)) none] } :: rest⟩ s w := by
  have h0 := hw.word (i := 0) (n := p) rfl (s := "builtin parameter") (t := "builtin argument")
  have h1 := hw.word (i := 1) (n := n) rfl (s := "builtin parameter") (t := "builtin argument")
  unfold StepTo
  rw [step_atStmt P _ hat]
  simp only [execStatement, statementWork, hfn, expectSome_some, pure_bind, hk, hargs, hw.scalar, h0, h1,
    heldCopies_empty fr hc]
  split
  · next hany =>
    exfalso
    obtain ⟨c, hc', hw⟩ := List.any_eq_true.mp hany
    rcases List.mem_cons.mp hc' with rfl | hc'
    · rw [hat.work] at hw; simp at hw
    · obtain ⟨it, hit, hunw⟩ := List.any_eq_true.mp hw
      have hall := List.all_eq_true.mp (hq c hc').1 it hit
      cases it <;> simp at hunw hall
  · rfl

/-- The call `st` of `Revert` or `ReturnData`, against U's terminator `t`. -/
def heapHaltOk (P : Program) (r : FnRec) (a : Abs) (F : AbsU) (st : Statement) (t : Fe.Sonatina.H.HTerm) : Bool :=
  match st with
  | ⟨_, .define _ (.call _ g args effs)⟩ =>
    match P.funcs[g]? with
    | some f => match f.kind with
      | .intrinsic (.builtin bn) ps _ _ =>
        effs.isEmpty && ps.size == args.size && ps.toList.all (wordParam P) &&
          match bn, t with
          | .Revert, .base (.evmRevert p n) | .ReturnData, .base (.evmReturn p n) =>
            opsOk r a args.toList [(p, true), (n, false)] && F.readsV (F.op p) (F.op n)
          | _, _ => false
      | _ => false
    | none => false
  | _ => false

/-- **A halt with heap bytes**: U's halt gives the bytes the spec's does. -/
theorem heapHaltOk_sound {st : Statement} {t : Fe.Sonatina.H.HTerm} {out : Fe.Sonatina.H.Outcome}
    (hok : heapHaltOk P r a F st t = true) (hinv : Inv G s base P b r fr env a) (hf : HFacts β F G env hs)
    (hat : AtStmt fr blk st) (hrel : StRel G s w hs) (hq : QuietB rest)
    (ht : Fe.Sonatina.H.stepTerm I env hs t = .halt out) :
    ∃ e, (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s' w' ∧
      StepExits P (specHost regionLen creations) I m s' w' e) ∧ OutMatches out e := by
  unfold heapHaltOk at hok
  split at hok
  swap; · cases hok
  split at hok
  swap; · cases hok
  next f hfn =>
  split at hok
  swap; · cases hok
  next hk =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨heff, hsz⟩, hpar⟩, hok⟩ := hok
  obtain rfl := Array.isEmpty_iff.mp heff
  split at hok
  case h_3 => cases hok
  all_goals
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hops, hrd⟩ := hok
    obtain ⟨vs, ws, hvs, hl, hws, hor⟩ := opsOk_rel hinv hrel hops
    obtain ⟨p, _, h, rfl, hp, hw, -, hor⟩ := hor.cons_inv
    obtain ⟨n, _, rfl, hn, hlt, hor⟩ := hor.word_inv
    obtain rfl := hor.nil_inv
    rename_i args _ _ _ _ _ _ _ _ _ _ _
    have hargs : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure vs.toArray := by
      rw [Array.mapM_eq_mapM_toList, hvs]; rfl
    have hwa : WordArgs P _ vs.toArray [p, n] :=
      ⟨by simpa [hl] using hsz, fun p hp => List.all_eq_true.mp hpar p hp, by simpa using hws⟩
    obtain ⟨hacc, hwr⟩ := hf.reads hrel hp hw (readsV_reads hf hn hrd)
    obtain ⟨rg, hr, hb⟩ := hrel.readRange hacc hwr
    simp only [Fe.Sonatina.H.stepTerm, hp, hn, hw.scalar, int_scalar, Bool.and_self, ite_true,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hr, hb, Fe.Sonatina.H.TRes.halt.injEq] at ht
  · exact ⟨_, ⟨_, _, _, .refl _ _ _, stepExits_builtin hat hfn hk rfl hargs hwa.scalar (exec_revert hwa)⟩, _, ht.symm,
      .revert _⟩
  · have hbk : (fr.body.blocks[fr.block]?).isSome = true := by rw [hat.block]; rfl
    obtain ⟨m, hst, hx⟩ := steps_unwindMem (P := P) (I := I) (s := s) (w := w) (p := p) (n := n)
      (regionLen := regionLen) (cr := creations) hq hbk
    exact ⟨_, ⟨m, s, w, .step (stepTo_returnData hat hargs hfn hk hwa hinv.noCopies hq)
      (.step (stepTo_storeBacksNil P _ I (fr := { fr with work := [.storeBacks [], .unwind (.inl (p, n)) none] })
        (items := [.unwind (.inl (p, n)) none]) hat.block) hst), hx⟩, _, ht.symm, .stop hrel.1⟩

end Sound

end Fe.Link2
