import Fe.Sonatina.Link2.SendValueHelpers

/-!
# Link 2 M5a: Soundness of `finish_raw_call`, `raw_call`, and `Call::send_value`

Kernel-verified soundness proofs for:
- Builtin & place stepping utilities (`step_call_rds_ok`, `step_call_evmCall_ok`, `step_call_evmCall_exit`,
  `steps_borrow_capTarget_mut`, `steps_makeView_root`, `steps_borrow_root_mut`, `steps_store_root`,
  `steps_drop_value_noop`, `steps_drop_root_call`)
- `finishRawCall_sound`
- `rawCall_sound`
- `sendValue_sound` (top-level `FuncSim` interface for `Call::send_value`)
-/

namespace Fe.Link2.SendValue

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem Fe.Link2 Fe.Link2.Events
open Fe.Sonatina.H (HStmt HBlock HFunc HModule HTerm HEnv HSection ExecBody ExecBlocks ExecFunc BOut FOut
  stepTerm stepInst bindVals evalOp MByte align32 heapBudget)

/-! ## 1. Builtin and place stepping utilities -/

private theorem list_mapM_eq_pure {α β : Type} {f : α → InterpM Fe.EVM.Env World β} {g : α → β}
    {xs : List α} (h : ∀ x ∈ xs, f x = pure (g x)) :
    xs.mapM f = pure (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    rw [List.mapM_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp only [pure_bind, List.map_cons]

private theorem scalarArgs_nonRef_sv {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {ps : Array TypeId} {args : Array Value} {s : InterpState}
    (hsz : ps.size = args.size)
    (hty : ∀ i < ps.size, P.types[ps[i]!]?.isSome = true)
    (hnoRef : ∀ i < args.size, ∀ r, args[i]! ≠ .ref r) :
    ((scalarArgs P host false ps args).run s).run =
      pure (.ok ((ps.map (unwrapViewTy P), args), s)) := by
  have hall : ∀ p ∈ (ps.zip args).toList, P.types[p.1]?.isSome = true ∧ ∀ r, p.2 ≠ .ref r := by
    intro p hp
    rw [List.mem_iff_getElem?] at hp
    obtain ⟨i, hi⟩ := hp
    have hlt : i < (ps.zip args).size := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simpa using this
    have hlt1 : i < ps.size := by rw [Array.size_zip] at hlt; omega
    have hlt2 : i < args.size := by omega
    have hget : (ps.zip args)[i] = (ps[i], args[i]) := Array.getElem_zip
    have hpEq : p = (ps[i], args[i]) := by
      have h1 := Array.getElem?_eq_getElem hlt
      rw [← Array.getElem?_toList] at h1
      rw [hi] at h1; cases h1; exact hget
    subst hpEq
    refine ⟨?_, ?_⟩
    · simpa [Array.getElem!_eq_getD, Array.getD, hlt1] using hty i hlt1
    · intro r; simpa [Array.getElem!_eq_getD, Array.getD, hlt2] using hnoRef i hlt2 r
  have hscalar : (scalarArgs P host false ps args : InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
      pure (ps.map (unwrapViewTy P), args) := by
    unfold scalarArgs
    rw [Array.mapM_eq_mapM_toList]
    rw [list_mapM_eq_pure (g := fun p => (unwrapViewTy P p.1, p.2))]
    · simp only [map_pure, pure_bind]
      congr 1; congr 1
      · apply Array.ext
        · simp [hsz]
        · intro i hi1 hi2; simp
      · apply Array.ext
        · simp [hsz]
        · intro i hi1 hi2; simp
    · intro x hx
      obtain ⟨param, arg⟩ := x
      obtain ⟨ht0, hnr0⟩ := hall (param, arg) hx
      obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.mp ht0
      simp only [Fold.typeInfo_eq hti, pure_bind]
      cases htk : ti.kind with
      | capability ck target =>
        cases hv : arg with
        | ref r => exact absurd hv (hnr0 r)
        | _ =>
          have huw : unwrapViewTy P param = target := by unfold unwrapViewTy; simp [hti, htk]
          rw [huw]
      | _ =>
        have huw : unwrapViewTy P param = param := by unfold unwrapViewTy; simp [hti, htk]
        rw [huw]
  rw [hscalar]; rfl

private theorem toWord_wordOrPtr_sv {P : Program}
    {ty : TypeId} {v : Value} {n : Nat}
    (hv : (v = .int n ∧ n < 2 ^ 256) ∨ v = .ptr n)
    (hty : Fe.Link2.isIntTy P ty 256 false = true ∨ Fe.Link2.isPtrTy P ty = true) :
    (toWord P ty v : InterpM Fe.EVM.Env World Nat) = pure n := by
  rcases hty with hi | hp
  · unfold Fe.Link2.isIntTy at hi
    cases hti : P.types[ty]? with
    | none => simp [hti] at hi
    | some info =>
      rw [hti] at hi; dsimp only at hi; cases hk : info.kind with
      | int bits signed =>
        rw [hk] at hi; simp only [beq_iff_eq] at hi
        cases hi
        rcases hv with ⟨rfl, hn⟩ | rfl
        · unfold toWord peelScalar
          simp only [Fold.typeInfo_eq hti, pure_bind, oneField, fieldTys, hk, Option.map_none]
          have hm : ((n : Int) % (wordMod : Int)).toNat = n := by unfold wordMod; omega
          simp [hm]
        · unfold toWord peelScalar
          simp [Fold.typeInfo_eq hti, oneField, fieldTys, hk]
      | _ => simp [hk] at hi
  · unfold Fe.Link2.isPtrTy at hp
    cases hti : P.types[ty]? with
    | none => simp [hti] at hp
    | some info =>
      rw [hti] at hp; cases hk : info.kind with
      | ptr _ =>
        rcases hv with ⟨rfl, hn⟩ | rfl
        · unfold toWord peelScalar
          simp only [Fold.typeInfo_eq hti, pure_bind, oneField, fieldTys, hk, Option.map_none]
          have hm : ((n : Int) % (wordMod : Int)).toNat = n := by unfold wordMod; omega
          simp [hm]
        · unfold toWord peelScalar
          simp [Fold.typeInfo_eq hti, oneField, fieldTys, hk]
      | _ => simp [hk] at hp

private theorem ofWord_u256_sv {P : Program}
    {ty : TypeId} {k n : Nat} (hn : n < 2 ^ 256) (h : Fe.Link2.isIntTy P ty 256 false = true) :
    (ofWord P k ty n : InterpM Fe.EVM.Env World Value) = pure (.int n) := by
  unfold Fe.Link2.isIntTy at h
  cases hti : P.types[ty]? with
  | none => simp [hti] at h
  | some info =>
    rw [hti] at h; dsimp only at h; cases hk : info.kind with
    | int bits signed =>
      rw [hk] at h; simp only [beq_iff_eq] at h
      cases h
      unfold ofWord
      simp only [Fold.typeInfo_eq hti, hk, pure_bind, Sem.IntTy.ofPattern,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hn]
    | _ => simp [hk] at h

private theorem liftHost_run {α : Type} (m : Fe.M Fe.EVM.Env World α) (s : InterpState) :
    ((liftHost m : InterpM Fe.EVM.Env World α).run s).run = (fun a => Except.ok (a, s)) <$> m := rfl

/-- 1-step `Builtin.ReturnDataSize` call on `specHost`. -/
theorem step_call_rds_ok {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {site : String}
    {callee : FuncId} {rds : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call site callee #[] #[])⟩)
    (hbi : rdsBuiltinOk P callee = true)
    (hrds : ((specHost regionLen creations).ctx .returnDataSize).exec I w = some (.ok (rds, w)))
    (hrdsLt : rds < 2 ^ 256)
    (hv : v < fr.env.size) :
    StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int rds)).succ :: rest⟩ s w := by
  unfold rdsBuiltinOk at hbi
  cases hfn : P.funcs[callee]? with
  | none => simp [hfn] at hbi
  | some fn =>
    rw [hfn] at hbi; dsimp only at hbi
    cases hfk : fn.kind with
    | body _ _ _ _ _ => simp [hfk] at hbi
    | intrinsic kind ps res ta =>
      rw [hfk] at hbi
      cases kind with
      | builtin bi =>
        cases bi with
        | ReturnDataSize =>
          simp only [Bool.and_eq_true, Array.isEmpty_iff] at hbi
          obtain ⟨hps, hres⟩ := hbi
          have hof : (ofWord P (P.types.size + 1) res rds : InterpM Fe.EVM.Env World Value) = pure (.int rds) :=
            ofWord_u256_sv hrdsLt hres
          have hsc0 : ((scalarArgs P (specHost regionLen creations) false #[] #[]).run s).run =
              pure (.ok ((#[], #[]), s)) := by
            unfold scalarArgs; simp
          have hint : ((intrinsic P (specHost regionLen creations) (.builtin .ReturnDataSize) ps res ta #[]).run s).run.exec I w =
              some (.ok (.ok (.int rds, s), w)) := by
            unfold intrinsic
            simp only [hps, show (#[] : Array TypeId).size = 0 from rfl, show (#[] : Array Value).size = 0 from rfl,
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
            rw [hsc0]
            simp only [Fe.M.exec_pure, Fe.M.exec_bind, Array.getElem?_empty, Option.orElse_eq_orElse,
              Option.orElse_eq_or, Option.none_or, expectSome_some, StateT.run_pure, ExceptT.run_pure,
              liftHost_run, Fe.M.exec_map, hrds, hof]
          unfold StepTo
          rw [step_atStmt P (specHost regionLen creations) hat]
          simp only [execStatement, statementWork, Array.mapM_empty, pure_bind,
            hfn, hfk, expectSome_some, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
            StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure]
          rw [hps, hsc0]
          simp only [Fe.M.exec_pure, Fe.M.exec_bind]
          rw [← hps, hint]
          simp only [define_eq (fr := fr) hv, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Fe.M.exec_bind,
            next_eq (fr := fr.setVal v (.int rds)) hat.flags hat.block hat.stmt]
          rfl
        | _ => simp at hbi
      | _ => simp at hbi

/-- Evaluate `intrinsic Builtin.Call` on 7 word/ptr args to `specHost.messageCall .call`. -/
private theorem intrinsic_evmCall_exec {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {ps : Array TypeId} {res : TypeId} {ta : Array TypeId}
    {g a val ap al rp rl : Nat} {v3 v5 : Value} {s : InterpState} {w : World}
    (hpsSz : ps.size = 7)
    (hpsOk : ps.all (isWordOrPtrTy P) = true)
    (hres : Fe.Link2.isIntTy P res 256 false = true)
    (hg : g < 2 ^ 256) (ha : a < 2 ^ 256) (hval : val < 2 ^ 256)
    (hv3 : (v3 = .int ap ∧ ap < 2 ^ 256) ∨ v3 = .ptr ap) (hal : al < 2 ^ 256)
    (hv5 : (v5 = .int rp ∧ rp < 2 ^ 256) ∨ v5 = .ptr rp) (hrl : rl < 2 ^ 256) :
    let argv : Array Value := #[.int g, .int a, .int val, v3, .int al, v5, .int rl]
    let words : Array Nat := #[g, a, val, ap, al, rp, rl]
    (∀ z w', ((specHost regionLen creations).messageCall .call words).exec I w = some (.ok (some z, w')) →
      z < 2 ^ 256 →
      (((intrinsic P (specHost regionLen creations) (.builtin .Call) ps res ta argv).run s).run).exec I w =
        some (.ok (.ok (.int z, s), w'))) ∧
    (∀ e, ((specHost regionLen creations).messageCall .call words).exec I w = some (.error e) →
      (((intrinsic P (specHost regionLen creations) (.builtin .Call) ps res ta argv).run s).run).exec I w =
        some (.error e)) := by
  intro argv words
  have hpi : ∀ i (hi : i < 7), P.types[ps[i]'(by omega)]?.isSome = true ∧
      (Fe.Link2.isIntTy P (unwrapViewTy P (ps[i]'(by omega))) 256 false = true ∨
       Fe.Link2.isPtrTy P (unwrapViewTy P (ps[i]'(by omega))) = true) := by
    intro i hi
    have hok := (Array.all_eq_true.mp hpsOk) i (by omega)
    unfold isWordOrPtrTy at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    exact hok
  have hsc : ((scalarArgs P (specHost regionLen creations) false ps argv).run s).run =
      pure (.ok ((ps.map (unwrapViewTy P), argv), s)) := by
    apply scalarArgs_nonRef_sv (by simp [argv, hpsSz])
    · intro i hi
      have h1 := (hpi i (by omega)).1
      simpa [Array.getElem!_eq_getD, Array.getD, hi] using h1
    · intro i hi r
      have hszA : argv.size = 7 := rfl
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [argv]
      · simp [argv]
      · simp [argv]
      · rcases hv3 with ⟨rfl, _⟩ | rfl <;> simp [argv]
      · simp [argv]
      · rcases hv5 with ⟨rfl, _⟩ | rfl <;> simp [argv]
      · simp [argv]
  have hpsU : ∀ i (hi : i < 7), (ps.map (unwrapViewTy P))[i]? = some (unwrapViewTy P (ps[i]'(by omega))) := by
    intro i hi; simp [Array.getElem?_map, Array.getElem?_eq_getElem (by omega : i < ps.size)]
  have hmapW : ((List.range 7).toArray.mapM (fun i => do
      toWord P (← expectSome "builtin parameter" (ps.map (unwrapViewTy P))[i]?)
        (← expectSome "builtin argument" argv[i]?)) : InterpM Fe.EVM.Env World (Array Nat)) = pure words := by
    have h0 := toWord_wordOrPtr_sv (P := P) (.inl ⟨rfl, hg⟩) (hpi 0 (by omega)).2
    have h1 := toWord_wordOrPtr_sv (P := P) (.inl ⟨rfl, ha⟩) (hpi 1 (by omega)).2
    have h2 := toWord_wordOrPtr_sv (P := P) (.inl ⟨rfl, hval⟩) (hpi 2 (by omega)).2
    have h3 := toWord_wordOrPtr_sv (P := P) hv3 (hpi 3 (by omega)).2
    have h4 := toWord_wordOrPtr_sv (P := P) (.inl ⟨rfl, hal⟩) (hpi 4 (by omega)).2
    have h5 := toWord_wordOrPtr_sv (P := P) hv5 (hpi 5 (by omega)).2
    have h6 := toWord_wordOrPtr_sv (P := P) (.inl ⟨rfl, hrl⟩) (hpi 6 (by omega)).2
    rw [Array.mapM_eq_mapM_toList]
    change ([0, 1, 2, 3, 4, 5, 6].mapM (fun i => do
      toWord P (← expectSome "builtin parameter" (ps.map (unwrapViewTy P))[i]?)
        (← expectSome "builtin argument" argv[i]?)) >>= fun l => pure l.toArray) = pure words
    simp only [List.mapM_cons, List.mapM_nil, hpsU 0 (by omega), hpsU 1 (by omega), hpsU 2 (by omega),
      hpsU 3 (by omega), hpsU 4 (by omega), hpsU 5 (by omega), hpsU 6 (by omega),
      show argv[0]? = some (.int g) from rfl, show argv[1]? = some (.int a) from rfl,
      show argv[2]? = some (.int val) from rfl, show argv[3]? = some v3 from rfl,
      show argv[4]? = some (.int al) from rfl, show argv[5]? = some v5 from rfl,
      show argv[6]? = some (.int rl) from rfl,
      expectSome_some, pure_bind, h0, h1, h2, h3, h4, h5, h6]
    rfl
  constructor
  · intro z w' hmc hz
    have hof : (ofWord P (P.types.size + 1) res z : InterpM Fe.EVM.Env World Value) = pure (.int z) :=
      ofWord_u256_sv hz hres
    unfold intrinsic
    simp only [hpsSz, show argv.size = 7 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
    rw [hsc]
    simp only [Fe.M.exec_pure, Fe.M.exec_bind, hpsU 0 (by omega), Option.orElse_eq_orElse, Option.orElse_eq_or,
      Option.some_or, expectSome_some, StateT.run_pure, ExceptT.run_pure]
    rw [show argv.size = 7 from rfl, hmapW]
    simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Fe.M.exec_bind, liftHost_run,
      Fe.M.exec_map, hmc, hof]
  · intro e hmc
    unfold intrinsic
    simp only [hpsSz, show argv.size = 7 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
    rw [hsc]
    simp only [Fe.M.exec_pure, Fe.M.exec_bind, hpsU 0 (by omega), Option.orElse_eq_orElse, Option.orElse_eq_or,
      Option.some_or, expectSome_some, StateT.run_pure, ExceptT.run_pure]
    rw [show argv.size = 7 from rfl, hmapW]
    simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Fe.M.exec_bind, liftHost_run,
      Fe.M.exec_map, hmc]

/-- 1-step `Builtin.Call` call that succeeds (`z ∈ {0, 1}`). -/
theorem step_call_evmCall_ok {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {site : String}
    {callee : FuncId} {args : Array Fe.IR.Operand}
    {g a val ap al rp rl z : Nat} {v3 v5 : Value} {rest : List Frame} {s : InterpState} {w w' : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call site callee args #[])⟩)
    (hargs : args.mapM (fun o => fr.value o.value) =
      (pure #[.int g, .int a, .int val, v3, .int al, v5, .int rl] : InterpM Fe.EVM.Env World (Array Value)))
    (hbi : callBuiltinOk P callee = true)
    (hg : g < 2 ^ 256) (ha : a < 2 ^ 256) (hval : val < 2 ^ 256)
    (hv3 : (v3 = .int ap ∧ ap < 2 ^ 256) ∨ v3 = .ptr ap) (hal : al < 2 ^ 256)
    (hv5 : (v5 = .int rp ∧ rp < 2 ^ 256) ∨ v5 = .ptr rp) (hrl : rl < 2 ^ 256)
    (hmc : ((specHost regionLen creations).messageCall .call #[g, a, val, ap, al, rp, rl]).exec I w = some (.ok (some z, w')))
    (hz : z < 2 ^ 256)
    (hv : v < fr.env.size) :
    StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int z)).succ :: rest⟩ s w' := by
  unfold callBuiltinOk at hbi
  cases hfn : P.funcs[callee]? with
  | none => simp [hfn] at hbi
  | some fn =>
    rw [hfn] at hbi; dsimp only at hbi
    cases hfk : fn.kind with
    | body _ _ _ _ _ => simp [hfk] at hbi
    | intrinsic ik ps res ta =>
      rw [hfk] at hbi; cases ik with
      | builtin bi =>
        cases bi with
        | Call =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hbi
          obtain ⟨⟨hpsSz, hpsOk⟩, hres⟩ := hbi
          have hsc : ((scalarArgs P (specHost regionLen creations) false ps
              #[.int g, .int a, .int val, v3, .int al, v5, .int rl]).run s).run =
              pure (.ok ((ps.map (unwrapViewTy P), #[.int g, .int a, .int val, v3, .int al, v5, .int rl]), s)) := by
            apply scalarArgs_nonRef_sv (by simp [hpsSz])
            · intro i hi
              have hok := (Array.all_eq_true.mp hpsOk) i (by omega)
              unfold isWordOrPtrTy at hok
              simpa [Array.getElem!_eq_getD, Array.getD, hi] using (Bool.and_eq_true _ _ |>.mp hok).1
            · intro i hi r
              have hszA : (#[Value.int g, .int a, .int val, v3, .int al, v5, .int rl]).size = 7 := rfl
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · rcases hv3 with ⟨rfl, _⟩ | rfl <;> simp
              · simp
              · rcases hv5 with ⟨rfl, _⟩ | rfl <;> simp
              · simp
          have hint := (intrinsic_evmCall_exec (P := P) (regionLen := regionLen) (creations := creations) (I := I)
            (ps := ps) (res := res) (ta := ta) (s := s) (w := w) hpsSz hpsOk hres hg ha hval hv3 hal hv5 hrl).1 z w' hmc hz
          unfold StepTo; rw [step_atStmt P (specHost regionLen creations) hat]
          simp only [execStatement, statementWork, hargs, hfn, hfk, expectSome_some, pure_bind,
            StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
            StateT.run_pure, ExceptT.run_pure]
          rw [hsc]; simp only [Fe.M.exec_pure, Fe.M.exec_bind]
          rw [hint]
          simp only [define_eq (fr := fr) hv, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Fe.M.exec_bind,
            next_eq (fr := fr.setVal v (.int z)) hat.flags hat.block hat.stmt]
          rfl
        | _ => simp at hbi
      | _ => simp at hbi

/-- 1-step `Builtin.Call` call that exits with `e` (e.g., `.static`). -/
theorem step_call_evmCall_exit {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {site : String}
    {callee : FuncId} {args : Array Fe.IR.Operand}
    {g a val ap al rp rl : Nat} {v3 v5 : Value} {rest : List Frame} {s : InterpState} {w : World} {e : Exit World}
    (hat : AtStmt fr blk ⟨sid, .define v (.call site callee args #[])⟩)
    (hargs : args.mapM (fun o => fr.value o.value) =
      (pure #[.int g, .int a, .int val, v3, .int al, v5, .int rl] : InterpM Fe.EVM.Env World (Array Value)))
    (hbi : callBuiltinOk P callee = true)
    (hg : g < 2 ^ 256) (ha : a < 2 ^ 256) (hval : val < 2 ^ 256)
    (hv3 : (v3 = .int ap ∧ ap < 2 ^ 256) ∨ v3 = .ptr ap) (hal : al < 2 ^ 256)
    (hv5 : (v5 = .int rp ∧ rp < 2 ^ 256) ∨ v5 = .ptr rp) (hrl : rl < 2 ^ 256)
    (hmc : ((specHost regionLen creations).messageCall .call #[g, a, val, ap, al, rp, rl]).exec I w = some (.error e)) :
    StepExits P (specHost regionLen creations) I ⟨fr :: rest⟩ s w e := by
  unfold callBuiltinOk at hbi
  cases hfn : P.funcs[callee]? with
  | none => simp [hfn] at hbi
  | some fn =>
    rw [hfn] at hbi; dsimp only at hbi
    cases hfk : fn.kind with
    | body _ _ _ _ _ => simp [hfk] at hbi
    | intrinsic ik ps res ta =>
      rw [hfk] at hbi; cases ik with
      | builtin bi =>
        cases bi with
        | Call =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hbi
          obtain ⟨⟨hpsSz, hpsOk⟩, hres⟩ := hbi
          have hsc : ((scalarArgs P (specHost regionLen creations) false ps
              #[.int g, .int a, .int val, v3, .int al, v5, .int rl]).run s).run =
              pure (.ok ((ps.map (unwrapViewTy P), #[.int g, .int a, .int val, v3, .int al, v5, .int rl]), s)) := by
            apply scalarArgs_nonRef_sv (by simp [hpsSz])
            · intro i hi
              have hok := (Array.all_eq_true.mp hpsOk) i (by omega)
              unfold isWordOrPtrTy at hok
              simpa [Array.getElem!_eq_getD, Array.getD, hi] using (Bool.and_eq_true _ _ |>.mp hok).1
            · intro i hi r
              have hszA : (#[Value.int g, .int a, .int val, v3, .int al, v5, .int rl]).size = 7 := rfl
              have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · rcases hv3 with ⟨rfl, _⟩ | rfl <;> simp
              · simp
              · rcases hv5 with ⟨rfl, _⟩ | rfl <;> simp
              · simp
          have hint := (intrinsic_evmCall_exec (P := P) (regionLen := regionLen) (creations := creations) (I := I)
            (ps := ps) (res := res) (ta := ta) (s := s) (w := w) hpsSz hpsOk hres hg ha hval hv3 hal hv5 hrl).2 e hmc
          unfold StepExits; rw [step_atStmt P (specHost regionLen creations) hat]
          simp only [execStatement, statementWork, hargs, hfn, hfk, expectSome_some, pure_bind,
            StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
            StateT.run_pure, ExceptT.run_pure]
          rw [hsc]; simp only [Fe.M.exec_pure, Fe.M.exec_bind]
          rw [hint]
        | _ => simp at hbi
      | _ => simp at hbi

/-- `borrow (capabilityTarget car) [] .mut _` on a cell ref produces `.ref (.cell c [])` without lane copy. -/
theorem steps_borrow_capTarget_mut {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v car : ValueId} {ty innerTy : TypeId}
    {ck : Fe.IR.CapabilityKind} {cinfo : Fe.IR.TypeInfo} {prov : Option Fe.IR.AddressSpace} {c : Nat}
    {vi : Fe.IR.ValueInfo} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.borrow ⟨.capabilityTarget car, #[], ty⟩ .mut prov)⟩)
    (hvi : fr.body.values[car]? = some vi)
    (hcinfo : P.types[vi.ty]? = some cinfo) (hck : cinfo.kind = .capability ck innerTy)
    (hcar : fr.env[car]? = some (some (.ref (.cell c []))))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell c []))).succ :: rest⟩ s w := by
  simpa [pinRef, wholeRef] using
    Fe.Link2.steps_capBorrow0 P host I hat hcar hvi hcinfo hck
      (by intro _ _ _ _ _ _ _ h; cases h) (by intro _; rfl) hv

/-- `makeView (.root ridx) [] .read` on a cell root produces `.ref (.cell c [])`. -/
theorem steps_makeView_root {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid ridx : Nat} {v : ValueId} {ty : TypeId} {rt : Fe.IR.RootInfo}
    {c : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.makeView ⟨.root ridx, #[], ty⟩ .read)⟩)
    (hrt : fr.body.roots[ridx]? = some rt)
    (hrc : fr.roots[ridx]? = some (some (.cell c [])))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell c []))).succ :: rest⟩ s w := by
  simpa [pinRef, wholeRef] using
    Fe.Link2.steps_plainRootView0 P host I hat hrt hrc rfl hv

/-- `borrow (.root ridx) [] .mut prov` on a cell root produces `.ref (.cell c [])`. -/
theorem steps_borrow_root_mut {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid ridx : Nat} {v : ValueId} {ty : TypeId}
    {prov : Option Fe.IR.AddressSpace} {rt : Fe.IR.RootInfo}
    {c : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.borrow ⟨.root ridx, #[], ty⟩ .mut prov)⟩)
    (hrt : fr.body.roots[ridx]? = some rt)
    (hrc : fr.roots[ridx]? = some (some (.cell c [])))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell c []))).succ :: rest⟩ s w := by
  simpa [pinRef, wholeRef] using
    Fe.Link2.steps_plainRootBorrow0 P host I hat hrt hrc rfl hv

/-- `store (.root ridx) [] <- op` into an uninitialized or initialized cell `c`. -/
theorem steps_store_root {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid ridx : Nat} {ty : TypeId} {op : Fe.IR.Operand}
    {rt : Fe.IR.RootInfo} {c : Nat} {old : Option Value} {val : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .store ⟨.root ridx, #[], ty⟩ op⟩)
    (hrt : fr.body.roots[ridx]? = some rt)
    (hrc : fr.roots[ridx]? = some (some (.cell c [])))
    (hval : fr.env[op.value]? = some (some val))
    (hc : s.cells[c]? = some old) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩
      { s with cells := s.cells.set c (some val) (Array.getElem?_eq_some_iff.mp hc).1 } w := by
  have hcid : c < s.cells.size := (Array.getElem?_eq_some_iff.mp hc).1
  have hcellGet : s.cells[c] = old := by
    have := Array.getElem?_eq_getElem hcid; rw [hc] at this; exact Option.some.inj this.symm
  let s' : InterpState := { s with cells := s.cells.set c (some val) hcid }
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.store ty val)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, Frame.value, hval, placeBase, hrt, hrc, expectSome_some, pure_bind]
    rfl
  have hwrRun : ((writeCell c [] val : InterpM Fe.EVM.Env World Unit).run s) = pure ((), s') := by
    cases old with
    | none =>
      simp only [writeCell, getThe, MonadStateOf.get, StateT.run_bind, stateT_get_run, pure_bind,
        hcid, ↓reduceDIte, hcellGet, List.isEmpty_nil]
      rfl
    | some v0 =>
      simp only [writeCell, getThe, MonadStateOf.get, StateT.run_bind, stateT_get_run, pure_bind,
        hcid, ↓reduceDIte, hcellGet, Value.set]
      rfl
  have hs2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.store ty val)] } :: rest⟩ s w
      ⟨{ fr with work := [.finish] } :: rest⟩ s' w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      storeRef, StateT.run_map, StateT.run_bind, StateT.run_pure, pure_bind, hwrRun, map_pure]
    rfl
  have hs3 : StepTo P host I ⟨{ fr with work := [.finish] } :: rest⟩ s' w ⟨fr.succ :: rest⟩ s' w :=
    stepTo_finish P host I (fr := { fr with work := [.finish] }) hat.flags hat.block hat.stmt rfl
  exact .step hs1 (.step hs2 (.single hs3))

/-- No-op `.drop (.value v)` when `dropNoopOk fr.body sid = true` (`parts = []`). -/
theorem steps_drop_value_noop {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {vi : Fe.IR.ValueInfo} {val : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .drop (.value v)⟩)
    (hd : dropNoopOk fr.body sid = true)
    (hvi : fr.body.values[v]? = some vi)
    (hval : fr.env[v]? = some (some val)) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  unfold dropNoopOk at hd
  cases hds : fr.body.drops with
  | none => simp [hds] at hd
  | some d =>
    rw [hds] at hd; dsimp only at hd
    cases hdr : d.drops.find? (·.statement == sid) with
    | none => simp [hdr] at hd
    | some dr =>
      rw [hdr] at hd; simp only [Array.isEmpty_iff] at hd
      have hpts : dr.parts.toList = [] := by simp [hd]
      let fw := ((fr.body.values[v]?.map (·.definition) == some (.entryParam 0)) &&
        match P.funcs[fr.func]? with | some { kind := .body _ _ dropImpl _ _, .. } => dropImpl | _ => false)
      have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
          ⟨{ fr with work := [.dropParts (.value val) vi.ty [] fw, .finish] } :: rest⟩ s w := by
        unfold StepTo; rw [step_atStmt P host hat]
        simp only [execStatement, statementWork, hds, hdr, Frame.valueTy, Frame.value,
          hvi, hval, expectSome_some, pure_bind, map_pure, hpts, fw,
          StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
        rfl
      have hs2 : StepTo P host I
          ⟨{ fr with work := [.dropParts (.value val) vi.ty [] fw, .finish] } :: rest⟩ s w
          ⟨{ fr with work := [.finish] } :: rest⟩ s w := by
        unfold StepTo
        simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
          StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
        rfl
      have hs3 : StepTo P host I ⟨{ fr with work := [.finish] } :: rest⟩ s w ⟨fr.succ :: rest⟩ s w :=
        stepTo_finish P host I (fr := { fr with work := [.finish] }) hat.flags hat.block hat.stmt rfl
      exact .step hs1 (.step hs2 (.single hs3))

/-- `.drop (.place ⟨.root ridx, #[], ty⟩)` for a `.localSlot` root calling `gDrop` (`MemBuffer::drop`). -/
theorem steps_drop_root_call {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid ridx : Nat} {ty : TypeId} {ti : Fe.IR.TypeInfo}
    {rt : Fe.IR.RootInfo} {name : Option String} {c : Nat} {gDrop : FuncId} {val : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .drop (.place ⟨.root ridx, #[], ty⟩)⟩)
    (hd : dropSingleOk fr.body sid = true)
    (hrt : fr.body.roots[ridx]? = some rt) (hrtKind : rt.kind = .localSlot name)
    (hrc : fr.roots[ridx]? = some (some (.cell c [])))
    (hti : P.types[ty]? = some ti) (hglue : ti.dropGlue = true) (himpl : ti.dropImpl = some gDrop)
    (hcell : s.cells[c]? = some (some val))
    (hpend : fr.pending = none)
    (hbodyD : (nBodyOf P gDrop).isSome = true)
    (hdrop : ∀ r', ReturnsTo P (specHost regionLen creations) I gDrop #[val] #[] r' s w unitValue s w) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  unfold dropSingleOk at hd
  cases hds : fr.body.drops with
  | none => simp [hds] at hd
  | some d =>
    rw [hds] at hd; dsimp only at hd
    cases hdr : d.drops.find? (·.statement == sid) with
    | none => simp [hdr] at hd
    | some dr =>
      rw [hdr] at hd; dsimp only at hd
      cases hpts : dr.parts.toList with
      | nil => simp [hpts] at hd
      | cons pt restP =>
        cases restP with
        | cons _ _ => simp [hpts] at hd
        | nil =>
          simp only [hpts, Bool.and_eq_true, Array.isEmpty_iff] at hd
          obtain ⟨hptFl, hptPth⟩ := hd
          let pl : Fe.IR.Place := ⟨.root ridx, #[], ty⟩
          have hnotOwn : (fr.body.roots[ridx]?.map (·.kind) == some (.paramPlace 0)) = false := by
            simp only [hrt, Option.map_some, hrtKind]; rfl
          have hs1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
              ⟨{ fr with work := [.dropParts (.place pl) ty [pt] false, .finish] } :: rest⟩ s w := by
            unfold StepTo; rw [step_atStmt P (specHost regionLen creations) hat]
            simp only [execStatement, statementWork, hds, hdr, hnotOwn, Bool.false_and,
              Array.isEmpty_empty, Bool.true_and, expectSome_some, pure_bind, map_pure, hpts,
              StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
            rfl
          have hflAll : (pt.flags.allM (fun flag => expectSome s!"no drop flag {flag}" fr.flags[flag]?) :
              InterpM Fe.EVM.Env World Bool) = pure true := by
            rw [hptFl]; simp
          have hpartTy : (partTy P ty pt.path : InterpM Fe.EVM.Env World TypeId) = pure ty := by
            rw [hptPth]; unfold partTy; simp
          have hs2 : StepTo P (specHost regionLen creations) I
              ⟨{ fr with work := [.dropParts (.place pl) ty [pt] false, .finish] } :: rest⟩ s w
              ⟨{ fr with work := [.dropPart ⟨.place pl, [], ty, [], false⟩, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
            unfold StepTo
            simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
              hflAll, hptPth, Array.toList_empty, List.map_nil, List.length_nil,
              List.range_zero, List.zip_nil_left, List.filterMapM_nil,
              StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
            rfl
          have hs3 : StepTo P (specHost regionLen creations) I
              ⟨{ fr with work := [.dropPart ⟨.place pl, [], ty, [], false⟩, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
              ⟨{ fr with work := [.destroy (.place pl) [] ty false, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
            unfold StepTo
            simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
              StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
            rfl
          have hs4 : StepTo P (specHost regionLen creations) I
              ⟨{ fr with work := [.destroy (.place pl) [] ty false, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
              ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.dropRead ty (.call gDrop)), .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
            unfold StepTo
            simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
              Fold.typeInfo_eq hti, hglue, Bool.not_true, Bool.and_false, Bool.false_eq_true,
              himpl, readForDrop, placeBase, hrt, hrc, pl, List.nil_append,
              List.cons_append, StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
            rfl
          have hs5 : StepTo P (specHost regionLen creations) I
              ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.dropRead ty (.call gDrop)), .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
              ⟨{ fr with work := [.call gDrop #[val], .dropped, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
            unfold StepTo
            simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
              loadRef, StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
              readCell_run (path := []) (x := val) (y := val) hcell rfl,
              afterDropRead, List.cons_append, List.nil_append]
            rfl
          unfold nBodyOf at hbodyD
          cases hfnD : P.funcs[gDrop]? with
          | none => simp [hfnD] at hbodyD
          | some fnD =>
            rw [hfnD] at hbodyD
            cases hfkD : fnD.kind with
            | intrinsic _ _ _ _ => simp [hfkD] at hbodyD
            | body owD prD drD resD bD =>
              let frWait : Frame := { fr with work := [.dropped, .dropParts (.place pl) ty [] false, .finish], pending := some ⟨.item, #[]⟩ }
              obtain ⟨frD0, sD0, wD0, frDR, hentD, hstepsD, hatRD⟩ := hdrop (frWait :: rest)
              have hs6 : StepTo P (specHost regionLen creations) I
                  ⟨{ fr with work := [.call gDrop #[val], .dropped, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
                  ⟨frD0 :: frWait :: rest⟩ sD0 wD0 := by
                unfold StepTo
                simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, hfnD, hfkD,
                  StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
                unfold EnterOk at hentD
                rw [hentD]
                simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                rfl
              have hs7 : StepTo P (specHost regionLen creations) I
                  ⟨frDR :: frWait :: rest⟩ s w
                  ⟨{ fr with work := [.dropParts (.place pl) ty [] false, .finish], pending := none } :: rest⟩ s w := by
                obtain ⟨hwR, hsR, hbR, hfR, blkR, retR, hblkR, hstR, htR, hvR⟩ := hatRD
                unfold StepTo
                simp only [Sem.step, hblkR, expectSome_some, pure_bind, hwR, hstR, hfR, htR, execTerminator,
                  hsR, hbR, Array.isEmpty_empty, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                  StateT.run_bind, ExceptT.run_bind]
                cases retR with
                | none =>
                  simp only [pure_bind, frWait, deliver, List.nil_append,
                    StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                | some opR =>
                  simp only [RetVal] at hvR
                  simp only [Frame.value, hvR, pure_bind, frWait, deliver, List.nil_append,
                    StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
              have hs8 : StepTo P (specHost regionLen creations) I
                  ⟨{ fr with work := [.dropParts (.place pl) ty [] false, .finish], pending := none } :: rest⟩ s w
                  ⟨{ fr with work := [.finish], pending := none } :: rest⟩ s w := by
                unfold StepTo
                simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
                  StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                rfl
              have hs9 : StepTo P (specHost regionLen creations) I
                  ⟨{ fr with work := [.finish], pending := none } :: rest⟩ s w
                  ⟨{ fr with pending := none }.succ :: rest⟩ s w :=
                stepTo_finish P (specHost regionLen creations) I (fr := { fr with work := [.finish], pending := none }) hat.flags hat.block hat.stmt rfl
              have hpendNone : { fr with pending := none }.succ = fr.succ := by
                cases fr; simp only at hpend; subst hpend; rfl
              exact .step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 (.step hs6
                (hstepsD.trans (.step hs7 (.step hs8 (.single (hpendNone ▸ hs9))))))))))

private theorem env_insert_ne {m : HEnv} {k1 k2 : Nat} {v : Fe.Sonatina.H.Val} (hne : k1 ≠ k2) :
    (m.insert k1 v)[k2]? = m[k2]? := by
  rw [Std.TreeMap.getElem?_insert]; simp [hne]

/-! ## 2. `std::evm::effects::finish_raw_call` (`finishRawCall_sound`) -/

private theorem finishRawCallU_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {objBlk cid succBit : Nat} {succBool : Bool}
    {ptrVal : Value} {st : Fe.Sonatina.H.State} {o : FOut} {G : W} {s : InterpState} {w : World}
    {f : HFunc} {a0 a1 v2 v4 v5 v9 v10 v15 id1 idThen id3 id4 : Nat}
    {bufS outS capU setLenU : String} {inc : List (Fe.Sonatina.Operand × Nat)} {b0 b1 b3 b4 : HBlock}
    (hfU : S.module.func? gU = some f)
    (hfp : f.params = [(a0, .int 1), (a1, .objRef (.struct bufS))])
    (hhd : f.blocks.head? = some b0)
    (hb0P : b0.phis = []) (hb0B : b0.body = []) (hb0t : b0.term = .base (.jump id1))
    (hfb1 : f.block? id1 = some b1) (hb1P : b1.phis = [])
    (hb1Body : b1.body = [
      ⟨[(v2, .int 256)], .base (.evm .returnDataSize [])⟩,
      ⟨[(v4, .int 256)], .base (.call capU [.var a1])⟩,
      ⟨[(v5, .int 1)], .base (.cmp .lt (.var v2) (.var v4))⟩])
    (hb1Term : b1.term = .base (.br (.var v5) idThen id3))
    (hfb3 : f.block? id3 = some b3) (hb3P : b3.phis = [])
    (hb3Body : b3.body = [⟨[(v9, .int 256)], .base (.call capU [.var a1])⟩])
    (hb3Term : b3.term = .base (.jump id4))
    (hfb4 : f.block? id4 = some b4)
    (hb4Phis : b4.phis = [⟨v10, .int 256, inc⟩])
    (hb4Body : b4.body = [
      ⟨[], .base (.call setLenU [.var a1, .var v10])⟩,
      ⟨[(v15, .struct outS)], .aggMake (.struct outS) [.op (.var a0), .op (.var v2)]⟩])
    (hb4Term : b4.term = .base (.ret [.var v15]))
    (houtS : isOutcomeStruct S.module outS = true)
    (hndU : [a0, a1, v2, v4, v5, v9, v10, v15].Nodup)
    (hinc : inc.find? (·.2 == id3) = some (.var v9, id3))
    (hcapUOk : memBufFieldLoadUOk S.module capU 2 = true)
    (hsetLenOk : setLenOk P S.module setLenU gN = true)
    (hrel : StRel G s w st)
    (hsucc : succBit = if succBool then 1 else 0)
    (hobj : ObjBlock st objBlk 96)
    (hnoObj : ∀ e ∈ G.objs, e.block ≠ objBlk)
    (hnoHeap : ∀ e ∈ G.heap, e.block ≠ objBlk)
    (hnoWr : ∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ objBlk)
    (hwr2 : (st.cellsAt objBlk 64 32).all Fe.Sonatina.H.MByte.written = true)
    (hld2 : st.load objBlk 64 (.int 256) = some (.int 256 0))
    (hcell : s.cells[cid]? = some (some (.agg #[ptrVal, .int 0, .int 0])))
    (hrun : ExecFunc S I gU [.int 1 succBit, .ptr objBlk 0] st o) :
    let rds := (UInt256.ofNat w.returnData.size).toNat
    let st' := st.write (.at objBlk 32) (Fe.Sonatina.H.Val.int 256 0).cells
    let s' := { s with cells := s.cells.set cid (some (.agg #[ptrVal, .int 0, .int 0])) (Array.getElem?_eq_some_iff.mp hcell).1 }
    o = .ret [.agg [.int 1 succBit, .int 256 rds]] st' ∧
    ObjBlock st' objBlk 96 ∧
    (∀ b ≠ objBlk, st'.blocks[b]? = st.blocks[b]?) ∧
    st'.heapReq = st.heapReq ∧
    (∀ rSL, ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cid []), .int 0] #[] rSL s w unitValue s' w) ∧
    StRel G s w st' := by
  intro rds st' s'
  obtain ⟨hevmRds, _, hrdsLt⟩ := StRel.returnDataSize (regionLen := regionLen) (creations := creations) (I := I) hrel
  have hsuccLt : succBit < 2 := by rw [hsucc]; cases succBool <;> decide
  cases hrun with
  | mk hfU' hhd' hbv hblksU =>
    rw [hfU] at hfU'; cases hfU'
    rw [hhd] at hhd'; cases hhd'
    rw [hfp] at hbv
    have henv0 := bindVals_empty_two hbv; subst henv0
    let env0 : HEnv := (({} : HEnv).insert a0 (.int 1 succBit)).insert a1 (.ptr objBlk 0)
    have hblks1 : ExecBlocks S I f env0 (some b0.id) id1 st o := by
      rcases hblocks_step_noPhis (hblock_head_eq hhd) hb0P hblksU with
        ⟨_, _, _, hbd0, ht0, hr1⟩ | ⟨_, _, _, hbd0, ht0, _⟩ | ⟨_, _, _, hbd0, ht0, _⟩ | ⟨_, hbd0, _⟩
      · rw [hb0B] at hbd0; cases hbd0; rw [hb0t] at ht0; cases ht0; exact hr1
      · rw [hb0B] at hbd0; cases hbd0; rw [hb0t] at ht0; cases ht0
      · rw [hb0B] at hbd0; cases hbd0; rw [hb0t] at ht0; cases ht0
      · rw [hb0B] at hbd0; cases hbd0
    simp only [List.nodup_cons, List.mem_cons, not_or] at hndU
    have hrdsStep : stepInst S.ctx I env0 st (.base (.evm .returnDataSize [])) = .ok [.int 256 rds] st := by
      simp [stepInst, hevmRds, rds]
    have ha1_1 : (env0.insert v2 (.int 256 rds))[a1]? = some (.ptr objBlk 0) := by
      rw [env_insert_ne (Ne.symm hndU.2.1.1)]
      simp [env0]
    have hargsCap1 : ([Fe.Sonatina.Operand.var a1]).mapM (evalOp (env0.insert v2 (.int 256 rds))) =
        some [.ptr objBlk 0] := by simp [evalOp, ha1_1]
    have hv2_2 : (((env0.insert v2 (.int 256 rds)).insert v4 (.int 256 0)))[v2]? = some (.int 256 rds) := by
      rw [env_insert_ne (Ne.symm hndU.2.2.1.1)]
      simp
    have hlt0 : stepInst S.ctx I ((env0.insert v2 (.int 256 rds)).insert v4 (.int 256 0)) st
        (.base (.cmp .lt (.var v2) (.var v4))) = .ok [.int 1 0] st := by
      have hv4_2 : (((env0.insert v2 (.int 256 rds)).insert v4 (.int 256 0)))[v4]? = some (.int 256 0) := by simp
      simp only [stepInst, evalOp, hv2_2, hv4_2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.bits, Fe.Sonatina.CmpOp.eval, ↓reduceIte,
        Nat.not_lt_zero, decide_false]
      rfl
    let env1c : HEnv := ((env0.insert v2 (.int 256 rds)).insert v4 (.int 256 0)).insert v5 (.int 1 0)
    have hblks3 : ExecBlocks S I f env1c (some id1) id3 st o := by
      rcases hblocks_step_noPhis hfb1 hb1P hblks1 with
        ⟨_, _, _, hbd1, ht1, hr3⟩ | ⟨_, _, _, hbd1, ht1, _⟩ | ⟨_, _, _, hbd1, ht1, _⟩ | ⟨_, hbd1, _⟩
      · rw [hb1Body] at hbd1
        obtain ⟨_, hbv1a, hrest1a⟩ := hbody_inst_ok hbd1 hrdsStep
        have := bindVals_one_insert hbv1a; subst this
        rcases hbody_call_step hrest1a hargsCap1 with ⟨_, _, _, hcallC1, hbv1b, hrest1b⟩ | ⟨_, hcallC1, hbad⟩
        · have hc1 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC1
          cases hc1
          have := bindVals_one_insert hbv1b; subst this
          obtain ⟨_, hbv1c, hrest1c⟩ := hbody_inst_ok hrest1b hlt0
          have := bindVals_one_insert hbv1c; subst this
          obtain ⟨rfl, rfl⟩ := hbody_nil_eq hrest1c
          rw [hb1Term] at ht1
          have hv5 : (((env0.insert v2 (.int 256 rds)).insert v4 (.int 256 0)).insert v5 (.int 1 0))[v5]? = some (.int 1 0) := by simp
          simp only [stepTerm, evalOp, hv5, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
            Fe.Sonatina.H.Val.word, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ht1
          cases ht1; exact hr3
        · have hc1 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC1
          cases hc1
      · rw [hb1Body] at hbd1
        obtain ⟨_, hbv1a, hrest1a⟩ := hbody_inst_ok hbd1 hrdsStep
        have := bindVals_one_insert hbv1a; subst this
        rcases hbody_call_step hrest1a hargsCap1 with ⟨_, _, _, hcallC1, hbv1b, hrest1b⟩ | ⟨_, hcallC1, _⟩
        · have hc1 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC1
          cases hc1
          have := bindVals_one_insert hbv1b; subst this
          obtain ⟨_, hbv1c, hrest1c⟩ := hbody_inst_ok hrest1b hlt0
          have := bindVals_one_insert hbv1c; subst this
          obtain ⟨rfl, rfl⟩ := hbody_nil_eq hrest1c; rw [hb1Term] at ht1
          have hv5 : (((env0.insert v2 (.int 256 rds)).insert v4 (.int 256 0)).insert v5 (.int 1 0))[v5]? = some (.int 1 0) := by simp
          simp only [stepTerm, evalOp, hv5, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
            Fe.Sonatina.H.Val.word, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ht1
          cases ht1
        · have hc1 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC1
          cases hc1
      · rw [hb1Body] at hbd1
        obtain ⟨_, hbv1a, hrest1a⟩ := hbody_inst_ok hbd1 hrdsStep
        have := bindVals_one_insert hbv1a; subst this
        rcases hbody_call_step hrest1a hargsCap1 with ⟨_, _, _, hcallC1, hbv1b, hrest1b⟩ | ⟨_, hcallC1, _⟩
        · have hc1 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC1
          cases hc1
          have := bindVals_one_insert hbv1b; subst this
          obtain ⟨_, hbv1c, hrest1c⟩ := hbody_inst_ok hrest1b hlt0
          have := bindVals_one_insert hbv1c; subst this
          obtain ⟨rfl, rfl⟩ := hbody_nil_eq hrest1c; rw [hb1Term] at ht1
          have hv5 : (((env0.insert v2 (.int 256 rds)).insert v4 (.int 256 0)).insert v5 (.int 1 0))[v5]? = some (.int 1 0) := by simp
          simp only [stepTerm, evalOp, hv5, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
            Fe.Sonatina.H.Val.word, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ht1
          cases ht1
        · have hc1 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC1
          cases hc1
      · rw [hb1Body] at hbd1
        obtain ⟨_, hbv1a, hrest1a⟩ := hbody_inst_ok hbd1 hrdsStep
        have := bindVals_one_insert hbv1a; subst this
        rcases hbody_call_step hrest1a hargsCap1 with ⟨_, _, _, hcallC1, hbv1b, hrest1b⟩ | ⟨_, hcallC1, _⟩
        · have hc1 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC1
          cases hc1
          have := bindVals_one_insert hbv1b; subst this
          obtain ⟨_, hbv1c, hrest1c⟩ := hbody_inst_ok hrest1b hlt0
          have := bindVals_one_insert hbv1c; subst this
          exact absurd (hbody_nil_eq hrest1c) (by simp)
        · have hc1 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC1
          cases hc1
    have ha1_3 : env1c[a1]? = some (.ptr objBlk 0) := by
      simp only [env1c]
      rw [env_insert_ne (Ne.symm hndU.2.1.2.2.1)]
      rw [env_insert_ne (Ne.symm hndU.2.1.2.1)]
      exact ha1_1
    have hargsCap3 : ([Fe.Sonatina.Operand.var a1]).mapM (evalOp env1c) = some [.ptr objBlk 0] := by
      simp [evalOp, ha1_3]
    let env3 : HEnv := env1c.insert v9 (.int 256 0)
    have hblks4 : ExecBlocks S I f env3 (some id3) id4 st o := by
      rcases hblocks_step_noPhis hfb3 hb3P hblks3 with
        ⟨_, _, _, hbd3, ht3, hr4⟩ | ⟨_, _, _, hbd3, ht3, _⟩ | ⟨_, _, _, hbd3, ht3, _⟩ | ⟨_, hbd3, _⟩
      · rw [hb3Body] at hbd3
        rcases hbody_call_step hbd3 hargsCap3 with ⟨_, _, _, hcallC3, hbv3, hrest3⟩ | ⟨_, hcallC3, _⟩
        · have hc3 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC3
          cases hc3
          have := bindVals_one_insert hbv3; subst this
          obtain ⟨rfl, rfl⟩ := hbody_nil_eq hrest3; rw [hb3Term] at ht3; cases ht3; exact hr4
        · have hc3 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC3
          cases hc3
      · rw [hb3Body] at hbd3
        rcases hbody_call_step hbd3 hargsCap3 with ⟨_, _, _, hcallC3, hbv3, hrest3⟩ | ⟨_, hcallC3, _⟩
        · have hc3 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC3
          cases hc3
          have := bindVals_one_insert hbv3; subst this
          obtain ⟨rfl, rfl⟩ := hbody_nil_eq hrest3; rw [hb3Term] at ht3; cases ht3
        · have hc3 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC3
          cases hc3
      · rw [hb3Body] at hbd3
        rcases hbody_call_step hbd3 hargsCap3 with ⟨_, _, _, hcallC3, hbv3, hrest3⟩ | ⟨_, hcallC3, _⟩
        · have hc3 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC3
          cases hc3
          have := bindVals_one_insert hbv3; subst this
          obtain ⟨rfl, rfl⟩ := hbody_nil_eq hrest3; rw [hb3Term] at ht3; cases ht3
        · have hc3 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC3
          cases hc3
      · rw [hb3Body] at hbd3
        rcases hbody_call_step hbd3 hargsCap3 with ⟨_, _, _, hcallC3, hbv3, hrest3⟩ | ⟨_, hcallC3, _⟩
        · have hc3 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC3
          cases hc3
          have := bindVals_one_insert hbv3; subst this
          exact absurd (hbody_nil_eq hrest3) (by simp)
        · have hc3 := memBufFieldLoadU_sound hcapUOk (.inr (.inr rfl)) hobj hwr2 hld2 hcallC3
          cases hc3
    let env4 : HEnv := env3.insert v10 (.int 256 0)
    have hent4 : Fe.Sonatina.H.enter S.module.structs env3 (some id3) b4 = some env4 := by
      unfold Fe.Sonatina.H.enter
      rw [hb4Phis]
      have hv9 : env3[v9]? = some (.int 256 0) := by simp [env3]
      simp [hinc, evalOp, hv9, bindVals, Fe.Sonatina.H.Val.fitsIn, env4]
    have ha1_4 : env4[a1]? = some (.ptr objBlk 0) := by
      simp only [env4, env3]
      rw [env_insert_ne (Ne.symm hndU.2.1.2.2.2.2.1)]
      rw [env_insert_ne (Ne.symm hndU.2.1.2.2.2.1)]
      exact ha1_3
    have hargsSL : ([Fe.Sonatina.Operand.var a1, .var v10]).mapM (evalOp env4) =
        some [.ptr objBlk 0, .int 256 0] := by
      have hv10 : env4[v10]? = some (.int 256 0) := by simp [env4]
      simp [evalOp, ha1_4, hv10]
    have ha0_4 : env4[a0]? = some (.int 1 succBit) := by
      simp only [env4, env3, env1c, env0]
      rw [env_insert_ne (Ne.symm hndU.1.2.2.2.2.2.1)]
      rw [env_insert_ne (Ne.symm hndU.1.2.2.2.2.1)]
      rw [env_insert_ne (Ne.symm hndU.1.2.2.2.1)]
      rw [env_insert_ne (Ne.symm hndU.1.2.2.1)]
      rw [env_insert_ne (Ne.symm hndU.1.2.1)]
      rw [env_insert_ne (Ne.symm hndU.1.1)]
      simp
    have hv2_4 : env4[v2]? = some (.int 256 rds) := by
      simp only [env4, env3, env1c]
      rw [env_insert_ne (Ne.symm hndU.2.2.1.2.2.2.1)]
      rw [env_insert_ne (Ne.symm hndU.2.2.1.2.2.1)]
      rw [env_insert_ne (Ne.symm hndU.2.2.1.2.1)]
      exact hv2_2
    have houtLkp : S.ctx.structs.lookup outS = some [.int 1, .int 256] := by
      unfold isOutcomeStruct at houtS; exact beq_iff_eq.mp houtS
    have haggOut : ∀ stX, stepInst S.ctx I env4 stX
        (.aggMake (.struct outS) [.op (.var a0), .op (.var v2)]) =
        .ok [.agg [.int 1 succBit, .int 256 rds]] stX := by
      intro stX
      have h1w : (1 : Nat) ∈ Fe.Sonatina.H.widths := by decide
      have h256w : (256 : Nat) ∈ Fe.Sonatina.H.widths := by decide
      simp [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, ha0_4, hv2_4, houtLkp,
        Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, Fe.Sonatina.Ty.fieldTys,
        Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.H.Val.fitsIn, h1w, h256w]
      omega
    have hbd4_spec : ∀ out, ExecBody S I env4 b4.body st out →
        out = .cont (env4.insert v15 (.agg [.int 1 succBit, .int 256 rds])) st' ∧
        ObjBlock st' objBlk 96 ∧
        (∀ b ≠ objBlk, st'.blocks[b]? = st.blocks[b]?) ∧
        st'.heapReq = st.heapReq ∧
        (∀ rSL, ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell cid []), .int 0] #[] rSL s w unitValue s' w) ∧
        StRel G s w st' := by
      intro out hbd4
      rw [hb4Body] at hbd4
      rcases hbody_call_step hbd4 hargsSL with ⟨_, _, _, hcallSL, hbv4a, hrest4a⟩ | ⟨_, hcallSL, _⟩
      · have hSL := setLen_sound (regionLen := regionLen) (creations := creations) (rest := [])
          hsetLenOk hrel hobj hnoObj hnoHeap hnoWr hwr2 hld2 (Nat.le_refl 0) (by decide) hcell hcallSL
        cases hSL.1
        simp [bindVals] at hbv4a; subst hbv4a
        obtain ⟨_, hbv4b, hrest4b⟩ := hbody_inst_ok hrest4a (haggOut _)
        have := bindVals_one_insert hbv4b; subst this
        cases hrest4b
        exact ⟨rfl, hSL.2.1, hSL.2.2.1, hSL.2.2.2.1,
          fun rSL => (setLen_sound (regionLen := regionLen) (creations := creations)
            (rest := rSL) hsetLenOk hrel hobj hnoObj hnoHeap hnoWr hwr2 hld2 (Nat.le_refl 0) (by decide) hcell hcallSL).2.2.2.2.1,
          hSL.2.2.2.2.2⟩
      · have hSL := setLen_sound (regionLen := regionLen) (creations := creations) (rest := [])
          hsetLenOk hrel hobj hnoObj hnoHeap hnoWr hwr2 hld2 (Nat.le_refl 0) (by decide) hcell hcallSL
        cases hSL.1
    have ht4_val : stepTerm I (env4.insert v15 (.agg [.int 1 succBit, .int 256 rds])) st' b4.term =
        .ret [.agg [.int 1 succBit, .int 256 rds]] := by
      rw [hb4Term]
      simp [stepTerm, evalOp]
    cases hblks4 with
    | goto hfb4' hent4' hbd4 ht4 _ =>
      rw [hfb4] at hfb4'; cases hfb4'; rw [hent4] at hent4'; cases hent4'
      obtain ⟨hcont, _⟩ := hbd4_spec _ hbd4; cases hcont
      rw [ht4_val] at ht4; cases ht4
    | ret hfb4' hent4' hbd4 ht4 =>
      rw [hfb4] at hfb4'; cases hfb4'; rw [hent4] at hent4'; cases hent4'
      obtain ⟨hcont, hobj', hne', hreq', hretSL, hrel'⟩ := hbd4_spec _ hbd4; cases hcont
      rw [ht4_val] at ht4; cases ht4
      exact ⟨rfl, hobj', hne', hreq', hretSL, hrel'⟩
    | halt hfb4' hent4' hbd4 ht4 =>
      rw [hfb4] at hfb4'; cases hfb4'; rw [hent4] at hent4'; cases hent4'
      obtain ⟨hcont, _⟩ := hbd4_spec _ hbd4; cases hcont
      rw [ht4_val] at ht4; cases ht4
    | bodyHalt hfb4' hent4' hbd4 =>
      rw [hfb4] at hfb4'; cases hfb4'; rw [hent4] at hent4'; cases hent4'
      obtain ⟨hcont, _⟩ := hbd4_spec _ hbd4; cases hcont

private theorem finishRawCallN_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gN rdsN capN setLenN : FuncId} {cid rds : Nat} {succBool : Bool}
    {ptrVal : Value} {s : InterpState} {w : World} {rest : List Frame}
    {b : Body} {blk0N blk2N blk3N : Block}
    {sid3 n3 sid4 n4 sid5 n5 sid6 n6 sid7 n7 sid8 n8 : Nat}
    {sid11 n11 sid12 n12 sid13 n13 p0N sid14 n14 sid15 n15 sid16 n16 sid17 n17 : Nat}
    {csR csC csC' csS : String} {argsR argsC argsC' argsS fields : Array Fe.IR.Operand} {effR effC effC' effS : Array Fe.IR.EffectArg}
    {f3 sc6 opL opR opCond f12 fp0 f0 nret : Fe.IR.Operand}
    {pth5 pth11 : Array Fe.IR.Step} {pty5 pty11 scTy aggTy : TypeId}
    {tThen : Fe.IR.Successor} {a2 a3 : Array Fe.IR.Operand}
    (hbN : bodyOf P gN = some b)
    (hInN : inputsShapeOk P b [isNonCapTy, isCapTy] = true)
    (hct1 : hasCapTarget P b 1 = true)
    (h0N : b.blocks[0]? = some blk0N) (h2N : b.blocks[2]? = some blk2N) (h3N : b.blocks[3]? = some blk3N)
    (hblk2Par : blk2N.params = #[])
    (hst0N : blk0N.statements.toList = [
      ⟨sid3, .define n3 (.call csR rdsN argsR effR)⟩,
      ⟨sid4, .define n4 (.forward f3)⟩,
      ⟨sid5, .define n5 (.makeView ⟨.capabilityTarget 1, pth5, pty5⟩ .read)⟩,
      ⟨sid6, .define n6 (.call csC capN argsC effC)⟩,
      ⟨sid7, .define n7 (.scalarCast sc6 scTy)⟩,
      ⟨sid8, .define n8 (.binary (.comp .lt) opL opR)⟩])
    (htm0N : blk0N.terminator = .branch opCond tThen ⟨2, a2⟩)
    (hst2N : blk2N.statements.toList = [
      ⟨sid11, .define n11 (.makeView ⟨.capabilityTarget 1, pth11, pty11⟩ .read)⟩,
      ⟨sid12, .define n12 (.call csC' capN argsC' effC')⟩,
      ⟨sid13, .define n13 (.forward f12)⟩])
    (htm2N : blk2N.terminator = .goto ⟨3, a3⟩)
    (hp3N : blk3N.params.toList = [p0N])
    (hst3N : blk3N.statements.toList = [
      ⟨sid14, .define n14 (.forward fp0)⟩,
      ⟨sid15, .define n15 (.call csS setLenN argsS effS)⟩,
      ⟨sid16, .define n16 (.forward f0)⟩,
      ⟨sid17, .define n17 (.aggregateMake aggTy fields)⟩])
    (htm3N : blk3N.terminator = .return (some nret))
    (hndN : [0, 1, n3, n4, n5, n6, n7, n8, n11, n12, n13, p0N, n14, n15, n16, n17].Nodup)
    (hn3 : n3 < b.values.size) (hn4 : n4 < b.values.size) (hn5 : n5 < b.values.size)
    (hn6 : n6 < b.values.size) (hn7 : n7 < b.values.size) (hn8 : n8 < b.values.size)
    (hn11 : n11 < b.values.size) (hn12 : n12 < b.values.size) (hn13 : n13 < b.values.size)
    (hp0N : p0N < b.values.size) (hn14 : n14 < b.values.size) (hn15 : n15 < b.values.size)
    (hn16 : n16 < b.values.size) (hn17 : n17 < b.values.size)
    (hrdsOk : rdsBuiltinOk P rdsN = true)
    (hcallR : callArgsIs argsR effR [] = true) (hf3 : f3.value = n3) (hpth5 : pth5 = #[])
    (hcallC : callArgsIs argsC effC [n5] = true) (hsc6 : sc6.value = n6)
    (hn6Ty : (b.values[n6]?.map fun vi => Fe.Link2.isIntTy P vi.ty 256 false).getD false = true)
    (hscTy : Fe.Link2.isIntTy P scTy 256 false = true)
    (hn4Ty : (b.values[n4]?.map fun vi => Fe.Link2.isIntTy P vi.ty 256 false).getD false = true)
    (hopL : opL.value = n4) (hopR : opR.value = n7) (hopCond : opCond.value = n8) (ha2 : a2 = #[])
    (hpth11 : pth11 = #[]) (hcallC' : callArgsIs argsC' effC' [n11] = true)
    (hf12 : f12.value = n12) (ha3 : argVals a3 = [n13]) (hfp0 : fp0.value = p0N)
    (hcallS : callArgsIs argsS effS [1, n14] = true) (hf0 : f0.value = 0)
    (hfields : argVals fields = [n16, n4]) (hnret : nret.value = n17)
    (hhostRds : ((specHost regionLen creations).ctx .returnDataSize).exec I w = some (.ok (rds, w)))
    (hrdsLt : rds < 2 ^ 256)
    (hcell : s.cells[cid]? = some (some (.agg #[ptrVal, .int 0, .int 0])))
    (hcapBody : (nBodyOf P capN).isSome = true)
    (hcapNRet : ∀ rC, ReturnsTo P (specHost regionLen creations) I capN #[.ref (.cell cid [])] #[] rC s w (.int 0) s w)
    (hsetLenBody : (nBodyOf P setLenN).isSome = true)
    (hretSL : ∀ rSL, ReturnsTo P (specHost regionLen creations) I setLenN #[.ref (.cell cid []), .int 0] #[] rSL s w unitValue
      { s with cells := s.cells.set cid (some (.agg #[ptrVal, .int 0, .int 0])) (Array.getElem?_eq_some_iff.mp hcell).1 } w) :
    let s' := { s with cells := s.cells.set cid (some (.agg #[ptrVal, .int 0, .int 0])) (Array.getElem?_eq_some_iff.mp hcell).1 }
    ReturnsTo P (specHost regionLen creations) I gN #[.bool succBool, .ref (.cell cid [])] #[] rest s w
      (.agg #[.bool succBool, .int rds]) s' w := by
  intro s'
  unfold bodyOf nBodyOf at hbN
  cases hfn : P.funcs[gN]? with
  | none => simp [hfn] at hbN
  | some func =>
    rw [hfn] at hbN; dsimp only at hbN
    cases hfk : func.kind with
    | intrinsic _ _ _ _ => simp [hfk] at hbN
    | body ow pr dr res b' =>
      rw [hfk] at hbN; simp at hbN; subst b'
      obtain ⟨fr0, hent, hnf, hfr0_b, hblk0, hst0, hw0, hfr0_ss, hfr0_br, hfr0_pn, hsz0, hget0⟩ :=
        enterInputsShape (host := specHost regionLen creations) (I := I) hfn hfk hInN
          (args := #[.bool succBool, .ref (.cell cid [])]) rfl (by
            intro i pred ti hpi hpt hcap
            match i with
            | 0 =>
              simp at hpi; subst hpi
              rcases hcap with ⟨ck, T, hck⟩
              simp [isNonCapTy, hck] at hpt
            | 1 => exact ⟨.cell cid [], rfl⟩
            | i + 2 => simp at hpi) (s := s) (w := w)
      obtain ⟨vi1, cinfo1, ck1, inner1, hvi1, hcinfo1, hck1⟩ := hasCapTarget_spec hct1
      simp only [List.nodup_cons, List.mem_cons, not_or] at hndN
      have h0_eq : fr0.env[0]? = some (some (.bool succBool)) := by
        simpa using hget0 0 (by decide)
      have h1_eq : fr0.env[1]? = some (some (.ref (.cell cid []))) := by
        simpa using hget0 1 (by decide)
      -- Phase 1: block 0 (stmts 0..5 + branch else -> block 2)
      obtain ⟨frB2, hsToB2, hB2_b, hB2_blk, hB2_st, hB2_w, hB2_ss, hB2_br, hB2_pn, hszB2, hB2_0, hB2_1, hB2_4⟩ :
          ∃ frB2 : Frame,
            Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨frB2 :: rest⟩ s w ∧
            frB2.body = b ∧ frB2.block = 2 ∧ frB2.stmt = 0 ∧ frB2.work = [] ∧
            frB2.sessions = #[] ∧ frB2.borrows = #[] ∧ frB2.pending = none ∧
            frB2.env.size = b.values.size ∧
            frB2.env[0]? = some (some (.bool succBool)) ∧
            frB2.env[1]? = some (some (.ref (.cell cid []))) ∧
            frB2.env[n4]? = some (some (.int rds)) := by
        have hst0' : blk0N.statements.size = 6 := by rw [← Array.length_toList, hst0N]; rfl
        have hs0_0 : blk0N.statements[0]? = some ⟨sid3, .define n3 (.call csR rdsN argsR effR)⟩ := by
          rw [← Array.getElem?_toList, hst0N]; rfl
        have hs0_1 : blk0N.statements[1]? = some ⟨sid4, .define n4 (.forward f3)⟩ := by
          rw [← Array.getElem?_toList, hst0N]; rfl
        have hs0_2 : blk0N.statements[2]? = some ⟨sid5, .define n5 (.makeView ⟨.capabilityTarget 1, #[], pty5⟩ .read)⟩ := by
          rw [← Array.getElem?_toList, hst0N, hpth5]; rfl
        have hs0_3 : blk0N.statements[3]? = some ⟨sid6, .define n6 (.call csC capN argsC effC)⟩ := by
          rw [← Array.getElem?_toList, hst0N]; rfl
        have hs0_4 : blk0N.statements[4]? = some ⟨sid7, .define n7 (.scalarCast sc6 scTy)⟩ := by
          rw [← Array.getElem?_toList, hst0N]; rfl
        have hs0_5 : blk0N.statements[5]? = some ⟨sid8, .define n8 (.binary (.comp .lt) opL opR)⟩ := by
          rw [← Array.getElem?_toList, hst0N]; rfl
        have hargsR0 : argsR = #[] ∧ effR = #[] := by
          unfold callArgsIs argVals at hcallR
          simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hcallR
          have : argsR.toList = [] := by
            cases hL : argsR.toList with
            | nil => rfl
            | cons _ _ => simp [hL] at hcallR
          exact ⟨Array.toList_eq_nil_iff.mp this, hcallR.1⟩
        obtain ⟨rfl, rfl⟩ := hargsR0
        have hS0 := step_call_rds_ok (P := P) (regionLen := regionLen) (creations := creations) (I := I)
          (AtStmt.mk (fr := fr0) (hfr0_b ▸ hnf) (by rw [hfr0_b, hblk0]; exact h0N) (by rw [hst0]; exact hs0_0) hw0)
          hrdsOk hhostRds hrdsLt (by rw [hsz0]; omega) (rest := rest) (s := s) (w := w)
        let fr1 := (fr0.setVal n3 (.int rds)).succ
        have hsz1 : fr1.env.size = b.values.size := by simp [fr1, Frame.succ, hsz0]
        have hS1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
          (AtStmt.mk (fr := fr1) (hfr0_b ▸ hnf) (by simp [fr1, Frame.succ, hfr0_b, hblk0]; exact h0N) (by simpa [fr1, Frame.succ, hst0] using hs0_1) rfl)
          (by rw [hf3]; dsimp only [fr1, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz0]; omega))
          (by rw [hsz1]; omega) (rest := rest) (s := s) (w := w)
        let fr2 := (fr1.setVal n4 (.int rds)).succ
        have hsz2 : fr2.env.size = b.values.size := by simp [fr2, Frame.succ, hsz1]
        have h1_fr2 : fr2.env[1]? = some (some (.ref (.cell cid []))) := by
          dsimp only [fr2, fr1, Frame.succ]
          rw [setVal_env_ne hndN.2.1.2.1, setVal_env_ne hndN.2.1.1]; exact h1_eq
        have hS2 := Fe.Link2.Events.steps_makeView_capTarget (P := P) (host := specHost regionLen creations) (I := I)
          (AtStmt.mk (fr := fr2) (hfr0_b ▸ hnf) (by simp [fr2, fr1, Frame.succ, hfr0_b, hblk0]; exact h0N) (by simpa [fr2, fr1, Frame.succ, hst0] using hs0_2) rfl)
          (by rw [show fr2.body = b from hfr0_b]; exact hvi1) hcinfo1 hck1 h1_fr2 (by rw [hsz2]; omega)
          (rest := rest) (s := s) (w := w)
        let fr3 := (fr2.setVal n5 (.ref (.cell cid []))).succ
        have hsz3 : fr3.env.size = b.values.size := by simp [fr3, Frame.succ, hsz2]
        have hcallC1 : ∃ opC, argsC = #[opC] ∧ opC.value = n5 ∧ effC = #[] := by
          unfold callArgsIs argVals at hcallC
          simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hcallC
          cases hL : argsC.toList with
          | nil => simp [hL] at hcallC
          | cons opC tl =>
            cases tl with
            | cons _ _ => simp [hL] at hcallC
            | nil =>
              simp [hL] at hcallC
              exact ⟨opC, by rw [← Array.toArray_toList (xs := argsC), hL], hcallC.2, hcallC.1⟩
        obtain ⟨opC, rfl, hopC, rfl⟩ := hcallC1
        have hS3 : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w ⟨(fr3.setVal n6 (.int 0)).succ :: rest⟩ s w := by
          have hmap : (#[opC] : Array Operand).mapM (fun o => fr3.value o.value) =
              (pure #[.ref (.cell cid [])] : InterpM Fe.EVM.Env World (Array Value)) := by
            have hg : fr3.env[opC.value]? = some (some (.ref (.cell cid []))) := by
              rw [hopC]; dsimp only [fr3, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz2]; omega)
            simp [Frame.value, hg]
          exact steps_call_body_define
            (AtStmt.mk (fr := fr3) (hfr0_b ▸ hnf) (by simp [fr3, fr2, fr1, Frame.succ, hfr0_b, hblk0]; exact h0N) (by simpa [fr3, fr2, fr1, Frame.succ, hst0] using hs0_3) rfl)
            hmap hcapBody (by rw [hsz3]; omega) hfr0_pn (hcapNRet _)
        -- Opaque boundary after stmt 3
        obtain ⟨fr4, hs04, h4_b, h4_blk, h4_st, h4_w, h4_ss, h4_br, h4_pn, hsz4, h4_0, h4_1, h4_4, h4_6⟩ :
            ∃ fr4 : Frame,
              Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr4 :: rest⟩ s w ∧
              fr4.body = b ∧ fr4.block = 0 ∧ fr4.stmt = 4 ∧ fr4.work = [] ∧
              fr4.sessions = #[] ∧ fr4.borrows = #[] ∧ fr4.pending = none ∧
              fr4.env.size = b.values.size ∧
              fr4.env[0]? = some (some (.bool succBool)) ∧
              fr4.env[1]? = some (some (.ref (.cell cid []))) ∧
              fr4.env[n4]? = some (some (.int rds)) ∧
              fr4.env[n6]? = some (some (.int 0)) := by
          refine ⟨(fr3.setVal n6 (.int 0)).succ,
            .step hS0 (.step hS1 (hS2.trans hS3)),
            hfr0_b, hblk0, by simp [fr3, fr2, fr1, Frame.succ, hst0], rfl, hfr0_ss, hfr0_br, hfr0_pn,
            by simp [Frame.succ, hsz3], ?_, ?_, ?_, ?_⟩
          · dsimp only [fr3, fr2, fr1, Frame.succ]
            rw [setVal_env_ne hndN.1.2.2.2.2.1, setVal_env_ne hndN.1.2.2.2.1, setVal_env_ne hndN.1.2.2.1, setVal_env_ne hndN.1.2.1]; exact h0_eq
          · dsimp only [fr3, fr2, fr1, Frame.succ]
            rw [setVal_env_ne hndN.2.1.2.2.2.1, setVal_env_ne hndN.2.1.2.2.1, setVal_env_ne hndN.2.1.2.1, setVal_env_ne hndN.2.1.1]; exact h1_eq
          · dsimp only [fr3, fr2, Frame.succ]
            rw [setVal_env_ne hndN.2.2.2.1.2.1, setVal_env_ne hndN.2.2.2.1.1]
            exact Fe.Link2.setVal_env_self (by rw [hsz1]; omega)
          · dsimp only [Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz3]; omega)
        -- Stmt 4: scalarCast n6 -> n7
        cases hvi6 : b.values[n6]? with
        | none => simp [hvi6] at hn6Ty
        | some vi6 =>
          rw [hvi6] at hn6Ty; simp only [Option.map_some, Option.getD_some] at hn6Ty
          have hS4_raw := step_define_scalarCast_int (P := P) (host := specHost regionLen creations) (I := I)
            (AtStmt.mk (fr := fr4) (h4_b ▸ hnf) (by rw [h4_b, h4_blk]; exact h0N) (by rw [h4_st]; exact hs0_4) h4_w)
            (by rw [hsc6]; exact h4_6) (by rw [hsc6, h4_b, hvi6]; rfl) hn6Ty hscTy (by rw [hsz4]; omega)
            (rest := rest) (s := s) (w := w)
          have hS4 : StepTo P (specHost regionLen creations) I ⟨fr4 :: rest⟩ s w ⟨(fr4.setVal n7 (.int 0)).succ :: rest⟩ s w := by
            simpa [Sem.IntTy.wrap, Sem.IntTy.ofPattern, Sem.IntTy.pattern] using hS4_raw
          let fr5 := (fr4.setVal n7 (.int 0)).succ
          have hsz5 : fr5.env.size = b.values.size := by simp [fr5, Frame.succ, hsz4]
          cases hvi4 : b.values[n4]? with
          | none => simp [hvi4] at hn4Ty
          | some vi4 =>
            rw [hvi4] at hn4Ty; simp only [Option.map_some, Option.getD_some] at hn4Ty
            have hS5 := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I)
              (AtStmt.mk (fr := fr5) (h4_b ▸ hnf) (by simp [fr5, Frame.succ, h4_b, h4_blk]; exact h0N) (by simpa [fr5, Frame.succ, h4_st] using hs0_5) rfl)
              (by rw [hopL]; dsimp only [fr5, Frame.succ]; rw [setVal_env_ne hndN.2.2.2.1.2.2.1]; exact h4_4)
              (by rw [hopR]; dsimp only [fr5, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz4]; omega))
              (by rw [hopL]; simp [fr5, Frame.succ, h4_b, hvi4]) hn4Ty
              (by rw [hsz5]; omega) (rest := rest) (s := s) (w := w)
            let fr6 := (fr5.setVal n8 (.bool (decide ((rds : Int) < 0)))).succ
            have hltF : decide ((rds : Int) < 0) = false := by simp
            have hbr := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I)
              (fr := fr6) (h4_b ▸ hnf) (by simp [fr6, fr5, Frame.succ, h4_b, h4_blk]; exact h0N)
              (by simp [fr6, fr5, Frame.succ, h4_st, hst0']) rfl htm0N
              (by rw [hopCond]; dsimp only [fr6, Frame.succ]; rw [hltF]; exact Fe.Link2.setVal_env_self (by rw [hsz5]; omega))
              (by simp [ha2]) (by simp [fr6, fr5, Frame.succ, h4_b]; exact h2N) hblk2Par
              (rest := rest) (s := s) (w := w)
            refine ⟨fr6.goto 2, hs04.trans (.step hS4 (.step hS5 (.single hbr))),
              h4_b, rfl, rfl, rfl, h4_ss, h4_br, h4_pn, by simp [fr6, Frame.succ, Frame.goto, hsz5], ?_, ?_, ?_⟩
            · dsimp only [fr6, fr5, Frame.succ, Frame.goto]
              rw [setVal_env_ne hndN.1.2.2.2.2.2.2.1, setVal_env_ne hndN.1.2.2.2.2.2.1]; exact h4_0
            · dsimp only [fr6, fr5, Frame.succ, Frame.goto]
              rw [setVal_env_ne hndN.2.1.2.2.2.2.2.1, setVal_env_ne hndN.2.1.2.2.2.2.1]; exact h4_1
            · dsimp only [fr6, fr5, Frame.succ, Frame.goto]
              rw [setVal_env_ne hndN.2.2.2.1.2.2.2.1, setVal_env_ne hndN.2.2.2.1.2.2.1]; exact h4_4
      -- Phase 2: block 2 (stmts 0..2 + goto block 3 with arg [n13])
      obtain ⟨frB3, hsToB3, hB3_b, hB3_blk, hB3_st, hB3_w, hB3_ss, hB3_br, hB3_pn, hszB3, hB3_0, hB3_1, hB3_4, hB3_p0⟩ :
          ∃ frB3 : Frame,
            Steps P (specHost regionLen creations) I ⟨frB2 :: rest⟩ s w ⟨frB3 :: rest⟩ s w ∧
            frB3.body = b ∧ frB3.block = 3 ∧ frB3.stmt = 0 ∧ frB3.work = [] ∧
            frB3.sessions = #[] ∧ frB3.borrows = #[] ∧ frB3.pending = none ∧
            frB3.env.size = b.values.size ∧
            frB3.env[0]? = some (some (.bool succBool)) ∧
            frB3.env[1]? = some (some (.ref (.cell cid []))) ∧
            frB3.env[n4]? = some (some (.int rds)) ∧
            frB3.env[p0N]? = some (some (.int 0)) := by
        have hst2' : blk2N.statements.size = 3 := by rw [← Array.length_toList, hst2N]; rfl
        have hs2_0 : blk2N.statements[0]? = some ⟨sid11, .define n11 (.makeView ⟨.capabilityTarget 1, #[], pty11⟩ .read)⟩ := by
          rw [← Array.getElem?_toList, hst2N, hpth11]; rfl
        have hs2_1 : blk2N.statements[1]? = some ⟨sid12, .define n12 (.call csC' capN argsC' effC')⟩ := by
          rw [← Array.getElem?_toList, hst2N]; rfl
        have hs2_2 : blk2N.statements[2]? = some ⟨sid13, .define n13 (.forward f12)⟩ := by
          rw [← Array.getElem?_toList, hst2N]; rfl
        have hS2_0 := Fe.Link2.Events.steps_makeView_capTarget (P := P) (host := specHost regionLen creations) (I := I)
          (AtStmt.mk (fr := frB2) (hB2_b ▸ hnf) (by rw [hB2_b, hB2_blk]; exact h2N) (by rw [hB2_st]; exact hs2_0) hB2_w)
          (by rw [hB2_b]; exact hvi1) hcinfo1 hck1 hB2_1 (by rw [hszB2]; omega)
          (rest := rest) (s := s) (w := w)
        let frB2_1 := (frB2.setVal n11 (.ref (.cell cid []))).succ
        have hszB2_1 : frB2_1.env.size = b.values.size := by simp [frB2_1, Frame.succ, hszB2]
        have hcallC2 : ∃ opC', argsC' = #[opC'] ∧ opC'.value = n11 ∧ effC' = #[] := by
          unfold callArgsIs argVals at hcallC'
          simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hcallC'
          cases hL : argsC'.toList with
          | nil => simp [hL] at hcallC'
          | cons opC' tl =>
            cases tl with
            | cons _ _ => simp [hL] at hcallC'
            | nil =>
              simp [hL] at hcallC'
              exact ⟨opC', by rw [← Array.toArray_toList (xs := argsC'), hL], hcallC'.2, hcallC'.1⟩
        obtain ⟨opC', rfl, hopC', rfl⟩ := hcallC2
        have hS2_1 : Steps P (specHost regionLen creations) I ⟨frB2_1 :: rest⟩ s w ⟨(frB2_1.setVal n12 (.int 0)).succ :: rest⟩ s w := by
          have hmap : (#[opC'] : Array Operand).mapM (fun o => frB2_1.value o.value) =
              (pure #[.ref (.cell cid [])] : InterpM Fe.EVM.Env World (Array Value)) := by
            have hg : frB2_1.env[opC'.value]? = some (some (.ref (.cell cid []))) := by
              rw [hopC']; dsimp only [frB2_1, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hszB2]; omega)
            simp [Frame.value, hg]
          exact steps_call_body_define
            (AtStmt.mk (fr := frB2_1) (hB2_b ▸ hnf) (by simp [frB2_1, Frame.succ, hB2_b, hB2_blk]; exact h2N) (by simpa [frB2_1, Frame.succ, hB2_st] using hs2_1) rfl)
            hmap hcapBody (by rw [hszB2_1]; omega) hB2_pn (hcapNRet _)
        let frB2_2 := (frB2_1.setVal n12 (.int 0)).succ
        have hszB2_2 : frB2_2.env.size = b.values.size := by simp [frB2_2, Frame.succ, hszB2_1]
        have hS2_2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
          (AtStmt.mk (fr := frB2_2) (hB2_b ▸ hnf) (by simp [frB2_2, frB2_1, Frame.succ, hB2_b, hB2_blk]; exact h2N) (by simpa [frB2_2, frB2_1, Frame.succ, hB2_st] using hs2_2) rfl)
          (by rw [hf12]; dsimp only [frB2_2, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hszB2_1]; omega))
          (by rw [hszB2_2]; omega) (rest := rest) (s := s) (w := w)
        let frB2_3 := (frB2_2.setVal n13 (.int 0)).succ
        have hszB2_3 : frB2_3.env.size = b.values.size := by simp [frB2_3, Frame.succ, hszB2_2]
        have ha3_eq : ∃ opA3, a3 = #[opA3] ∧ opA3.value = n13 := by
          unfold argVals at ha3
          cases hL : a3.toList with
          | nil => simp [hL] at ha3
          | cons opA3 tl =>
            cases tl with
            | cons _ _ => simp [hL] at ha3
            | nil =>
              simp [hL] at ha3
              exact ⟨opA3, by rw [← Array.toArray_toList (xs := a3), hL], ha3⟩
        obtain ⟨opA3, rfl, hopA3⟩ := ha3_eq
        have hbp3 : blk3N.params = #[p0N] := by rw [← Array.toArray_toList (xs := blk3N.params), hp3N]
        have hgt3 := step_term_goto1 (P := P) (host := specHost regionLen creations) (I := I)
          (fr := frB2_3) (hB2_b ▸ hnf)
          (by simp [frB2_3, frB2_2, frB2_1, Frame.succ, hB2_b, hB2_blk]; exact h2N)
          (by simp [frB2_3, frB2_2, frB2_1, Frame.succ, hB2_st, hst2']) rfl htm2N
          (by simp [frB2_3, frB2_2, frB2_1, Frame.succ, hB2_b]; exact h3N) hbp3
          (by rw [hopA3]; dsimp only [frB2_3, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hszB2_2]; omega))
          (by rw [hszB2_3]; omega) (rest := rest) (s := s) (w := w)
        refine ⟨(frB2_3.setVal p0N (.int 0)).goto 3,
          hS2_0.trans (hS2_1.trans (.step hS2_2 (.single hgt3))),
          hB2_b, rfl, rfl, rfl, hB2_ss, hB2_br, hB2_pn, by simp [hszB2_3], ?_, ?_, ?_, ?_⟩
        · dsimp only [frB2_3, frB2_2, frB2_1, Frame.succ, Frame.goto]
          rw [setVal_env_ne hndN.1.2.2.2.2.2.2.2.2.2.2.1, setVal_env_ne hndN.1.2.2.2.2.2.2.2.2.2.1,
            setVal_env_ne hndN.1.2.2.2.2.2.2.2.2.1, setVal_env_ne hndN.1.2.2.2.2.2.2.2.1]; exact hB2_0
        · dsimp only [frB2_3, frB2_2, frB2_1, Frame.succ, Frame.goto]
          rw [setVal_env_ne hndN.2.1.2.2.2.2.2.2.2.2.2.1, setVal_env_ne hndN.2.1.2.2.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.1.2.2.2.2.2.2.2.1, setVal_env_ne hndN.2.1.2.2.2.2.2.2.1]; exact hB2_1
        · dsimp only [frB2_3, frB2_2, frB2_1, Frame.succ, Frame.goto]
          rw [setVal_env_ne hndN.2.2.2.1.2.2.2.2.2.2.2.1, setVal_env_ne hndN.2.2.2.1.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.1.2.2.2.2.2.1, setVal_env_ne hndN.2.2.2.1.2.2.2.2.1]; exact hB2_4
        · exact Fe.Link2.setVal_env_self (by rw [hszB2_3]; omega)
      -- Phase 3: block 3 (stmts 0..3 + return n17)
      have hs3_0 : blk3N.statements[0]? = some ⟨sid14, .define n14 (.forward fp0)⟩ := by
        rw [← Array.getElem?_toList, hst3N]; rfl
      have hs3_1 : blk3N.statements[1]? = some ⟨sid15, .define n15 (.call csS setLenN argsS effS)⟩ := by
        rw [← Array.getElem?_toList, hst3N]; rfl
      have hs3_2 : blk3N.statements[2]? = some ⟨sid16, .define n16 (.forward f0)⟩ := by
        rw [← Array.getElem?_toList, hst3N]; rfl
      have hs3_3 : blk3N.statements[3]? = some ⟨sid17, .define n17 (.aggregateMake aggTy fields)⟩ := by
        rw [← Array.getElem?_toList, hst3N]; rfl
      have hs3_4 : blk3N.statements[4]? = none := by
        rw [← Array.getElem?_toList, hst3N]; rfl
      have hS3_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
        (AtStmt.mk (fr := frB3) (hB3_b ▸ hnf) (by rw [hB3_b, hB3_blk]; exact h3N) (by rw [hB3_st]; exact hs3_0) hB3_w)
        (by rw [hfp0]; exact hB3_p0) (by rw [hszB3]; omega) (rest := rest) (s := s) (w := w)
      let frB3_1 := (frB3.setVal n14 (.int 0)).succ
      have hszB3_1 : frB3_1.env.size = b.values.size := by simp [frB3_1, Frame.succ, hszB3]
      have hcallS2 : ∃ os0 os1, argsS = #[os0, os1] ∧ os0.value = 1 ∧ os1.value = n14 ∧ effS = #[] := by
        unfold callArgsIs argVals at hcallS
        simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hcallS
        cases hL : argsS.toList with
        | nil => simp [hL] at hcallS
        | cons os0 tl =>
          cases tl with
          | nil => simp [hL] at hcallS
          | cons os1 tl2 =>
            cases tl2 with
            | cons _ _ => simp [hL] at hcallS
            | nil =>
              simp [hL] at hcallS
              exact ⟨os0, os1, by rw [← Array.toArray_toList (xs := argsS), hL], hcallS.2.1, hcallS.2.2, hcallS.1⟩
      obtain ⟨os0, os1, rfl, hos0, hos1, rfl⟩ := hcallS2
      have hS3_1 : Steps P (specHost regionLen creations) I ⟨frB3_1 :: rest⟩ s w ⟨(frB3_1.setVal n15 unitValue).succ :: rest⟩ s' w := by
        have hmap : (#[os0, os1] : Array Operand).mapM (fun o => frB3_1.value o.value) =
            (pure #[.ref (.cell cid []), .int 0] : InterpM Fe.EVM.Env World (Array Value)) := by
          have hg0 : frB3_1.env[os0.value]? = some (some (.ref (.cell cid []))) := by
            rw [hos0]; dsimp only [frB3_1, Frame.succ]
            rw [setVal_env_ne hndN.2.1.2.2.2.2.2.2.2.2.2.2.1]; exact hB3_1
          have hg1 : frB3_1.env[os1.value]? = some (some (.int 0)) := by
            rw [hos1]; dsimp only [frB3_1, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hszB3]; omega)
          simp [Frame.value, hg0, hg1]
        exact steps_call_body_define
          (AtStmt.mk (fr := frB3_1) (hB3_b ▸ hnf) (by simp [frB3_1, Frame.succ, hB3_b, hB3_blk]; exact h3N) (by simpa [frB3_1, Frame.succ, hB3_st] using hs3_1) rfl)
          hmap hsetLenBody (by rw [hszB3_1]; omega) hB3_pn (hretSL _)
      let frB3_2 := (frB3_1.setVal n15 unitValue).succ
      have hszB3_2 : frB3_2.env.size = b.values.size := by simp [frB3_2, Frame.succ, hszB3_1]
      have hS3_2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
        (AtStmt.mk (fr := frB3_2) (hB3_b ▸ hnf) (by simp [frB3_2, frB3_1, Frame.succ, hB3_b, hB3_blk]; exact h3N) (by simpa [frB3_2, frB3_1, Frame.succ, hB3_st] using hs3_2) rfl)
        (by rw [hf0]; dsimp only [frB3_2, frB3_1, Frame.succ]
            rw [setVal_env_ne hndN.1.2.2.2.2.2.2.2.2.2.2.2.2.1, setVal_env_ne hndN.1.2.2.2.2.2.2.2.2.2.2.2.1]; exact hB3_0)
        (by rw [hszB3_2]; omega) (rest := rest) (s := s') (w := w)
      let frB3_3 := (frB3_2.setVal n16 (.bool succBool)).succ
      have hszB3_3 : frB3_3.env.size = b.values.size := by simp [frB3_3, Frame.succ, hszB3_2]
      have hflds2 : ∃ of0 of1, fields = #[of0, of1] ∧ of0.value = n16 ∧ of1.value = n4 := by
        unfold argVals at hfields
        cases hL : fields.toList with
        | nil => simp [hL] at hfields
        | cons of0 tl =>
          cases tl with
          | nil => simp [hL] at hfields
          | cons of1 tl2 =>
            cases tl2 with
            | cons _ _ => simp [hL] at hfields
            | nil =>
              simp [hL] at hfields
              exact ⟨of0, of1, by rw [← Array.toArray_toList (xs := fields), hL], hfields.1, hfields.2⟩
      obtain ⟨of0, of1, rfl, hof0, hof1⟩ := hflds2
      have hmapAgg : (#[of0, of1] : Array Operand).mapM (fun o => frB3_3.value o.value) =
          (pure #[.bool succBool, .int rds] : InterpM Fe.EVM.Env World (Array Value)) := by
        have hg0 : frB3_3.env[of0.value]? = some (some (.bool succBool)) := by
          rw [hof0]; dsimp only [frB3_3, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hszB3_2]; omega)
        have hg1 : frB3_3.env[of1.value]? = some (some (.int rds)) := by
          rw [hof1]; dsimp only [frB3_3, frB3_2, frB3_1, Frame.succ]
          rw [setVal_env_ne hndN.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.1.2.2.2.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.1.2.2.2.2.2.2.2.2.1]; exact hB3_4
        simp [Frame.value, hg0, hg1]
      have hS3_3 := step_define_aggMake (P := P) (host := specHost regionLen creations) (I := I)
        (AtStmt.mk (fr := frB3_3) (hB3_b ▸ hnf) (by simp [frB3_3, frB3_2, frB3_1, Frame.succ, hB3_b, hB3_blk]; exact h3N) (by simpa [frB3_3, frB3_2, frB3_1, Frame.succ, hB3_st] using hs3_3) rfl)
        hmapAgg (by rw [hszB3_3]; omega) (rest := rest) (s := s') (w := w)
      let frB3_4 := (frB3_3.setVal n17 (.agg #[.bool succBool, .int rds])).succ
      have hretN : AtReturn frB3_4 (.agg #[.bool succBool, .int rds]) :=
        atReturn_of (hB3_b ▸ hnf)
          (by simp [frB3_4, frB3_3, frB3_2, frB3_1, Frame.succ, hB3_b, hB3_blk]; exact h3N)
          (by simpa [frB3_4, frB3_3, frB3_2, frB3_1, Frame.succ, hB3_st] using hs3_4) htm3N rfl hB3_ss hB3_br
          (by dsimp only [RetVal, frB3_4, Frame.succ]; rw [hnret]; exact Fe.Link2.setVal_env_self (by rw [hszB3_3]; omega))
      exact ⟨fr0, s, w, frB3_4, hent,
        hsToB2.trans (hsToB3.trans (.step hS3_0 (hS3_1.trans (.step hS3_2 (.single hS3_3))))),
        hretN⟩

theorem finishRawCall_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {objBlk cid : Nat} {succBit : Nat} {succBool : Bool}
    {ptrVal : Value} {st : Fe.Sonatina.H.State} {o : FOut} {G : W} {s : InterpState} {w : World}
    {rest : List Frame}
    (hok : finishRawCallOk P S.module gU gN = true)
    (hrel : StRel G s w st)
    (hsucc : succBit = if succBool then 1 else 0)
    (hobj : ObjBlock st objBlk 96)
    (hnoObj : ∀ e ∈ G.objs, e.block ≠ objBlk)
    (hnoHeap : ∀ e ∈ G.heap, e.block ≠ objBlk)
    (hnoWr : ∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ objBlk)
    (hwr2 : (st.cellsAt objBlk 64 32).all Fe.Sonatina.H.MByte.written = true)
    (hld2 : st.load objBlk 64 (.int 256) = some (.int 256 0))
    (hcell : s.cells[cid]? = some (some (.agg #[ptrVal, .int 0, .int 0])))
    (hrun : ExecFunc S I gU [.int 1 succBit, .ptr objBlk 0] st o) :
    let rds := (UInt256.ofNat w.returnData.size).toNat
    let st' := st.write (.at objBlk 32) (Fe.Sonatina.H.Val.int 256 0).cells
    let s' := { s with cells := s.cells.set cid (some (.agg #[ptrVal, .int 0, .int 0])) (Array.getElem?_eq_some_iff.mp hcell).1 }
    o = .ret [.agg [.int 1 succBit, .int 256 rds]] st' ∧
    ObjBlock st' objBlk 96 ∧
    (∀ b ≠ objBlk, st'.blocks[b]? = st.blocks[b]?) ∧
    st'.heapReq = st.heapReq ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.bool succBool, .ref (.cell cid [])] #[] rest s w
      (.agg #[.bool succBool, .int rds]) s' w ∧
    StRel G s w st' := by
  intro rds st' s'
  unfold finishRawCallOk at hok
  cases hfU : S.module.func? gU with
  | none => simp [hfU] at hok
  | some f =>
    cases hbN : bodyOf P gN with
    | none => simp [hfU, hbN] at hok
    | some b =>
      rw [hfU, hbN] at hok; dsimp only at hok
      split at hok; swap; · cases hok
      rename_i a0 a1 bufS b0 hfp hhd
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
      obtain ⟨⟨⟨_, hb0P⟩, hb0B⟩, hU⟩ := hok
      split at hU; swap; · cases hU
      rename_i id1 hb0t
      cases hfb1 : f.block? id1 with
      | none => simp [hfb1] at hU
      | some b1 =>
        rw [hfb1] at hU; simp only [Bool.and_eq_true, List.isEmpty_iff] at hU
        obtain ⟨hb1P, hb1M⟩ := hU
        split at hb1M; swap; · cases hb1M
        rename_i v2 v4 capU ca1 v5 cv2 cv4 br5 idThen id3 hb1Body hb1Term
        simp only [Bool.and_eq_true, beq_iff_eq] at hb1M
        obtain ⟨⟨⟨⟨hca1, hcv2⟩, hcv4⟩, hbr5⟩, hfb3M⟩ := hb1M
        subst ca1 cv2 cv4 br5
        cases hfb3 : f.block? id3 with
        | none => simp [hfb3] at hfb3M
        | some b3 =>
          rw [hfb3] at hfb3M; simp only [Bool.and_eq_true, List.isEmpty_iff] at hfb3M
          obtain ⟨hb3P, hb3M⟩ := hfb3M
          split at hb3M; swap; · cases hb3M
          rename_i v9 capU' ca1' id4 hb3Body hb3Term
          simp only [Bool.and_eq_true, beq_iff_eq] at hb3M
          obtain ⟨⟨hcapEq, hca1'⟩, hfb4M⟩ := hb3M
          subst capU' ca1'
          cases hfb4 : f.block? id4 with
          | none => simp [hfb4] at hfb4M
          | some b4 =>
            rw [hfb4] at hfb4M; dsimp only at hfb4M
            split at hfb4M; swap; · cases hfb4M
            rename_i v10 inc setLenU sa1 sv10 v15 outS moutS ma0 mv2 rv15 hb4Phis hb4Body hb4Term
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfb4M
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨houtS, hmout⟩, hndU⟩, hinc⟩, hsa1⟩, hsv10⟩, hma0⟩, hmv2⟩, hrv15⟩, hInN⟩, hct1⟩, hNblks⟩ := hfb4M
            subst moutS sa1 sv10 ma0 mv2 rv15
            cases h0N : b.blocks[0]? with
            | none => simp [h0N] at hNblks
            | some blk0N =>
              cases h2N : b.blocks[2]? with
              | none => simp [h0N, h2N] at hNblks
              | some blk2N =>
                cases h3N : b.blocks[3]? with
                | none => simp [h0N, h2N, h3N] at hNblks
                | some blk3N =>
                  rw [h0N, h2N, h3N] at hNblks
                  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hNblks
                  obtain ⟨⟨_, hblk2Par⟩, hstsN⟩ := hNblks
                  split at hstsN; swap; · cases hstsN
                  rename_i sid3 n3 csR rdsN argsR effR sid4 n4 f3 sid5 n5 pth5 pty5
                    sid6 n6 csC capN argsC effC sid7 n7 sc6 scTy sid8 n8 opL opR opCond tThen a2
                    sid11 n11 pth11 pty11 sid12 n12 csC' capN' argsC' effC' sid13 n13 f12 a3 p0N
                    sid14 n14 fp0 sid15 n15 csS setLenN argsS effS sid16 n16 f0 sid17 n17 aggTy fields nret
                    hst0N htm0N hst2N htm2N hp3N hst3N htm3N
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff] at hstsN
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hndN, hn3⟩, hn4⟩, hn5⟩, hn6⟩, hn7⟩, hn8⟩, hn11⟩, hn12⟩, hn13⟩,
                    hp0N⟩, hn14⟩, hn15⟩, hn16⟩, hn17⟩, hrdsOk⟩, hcallR⟩, hf3⟩, hpth5⟩, hcallC⟩,
                    hsc6⟩, hn6Ty⟩, hscTy⟩, hn4Ty⟩, hopL⟩, hopR⟩, hopCond⟩, ha2⟩,
                    hpth11⟩, hcapN'⟩, hcallC'⟩, hf12⟩, ha3⟩, hfp0⟩, hcallS⟩, hf0⟩, hfields⟩, hnret⟩, hcapOk⟩, hsetLenOk⟩ := hstsN
                  subst capN'
                  obtain ⟨hretO, hobj', hne', hreq', hretSL, hrel'⟩ :=
                    finishRawCallU_sound (regionLen := regionLen) (creations := creations)
                      hfU hfp hhd hb0P hb0B hb0t hfb1 hb1P hb1Body hb1Term hfb3 hb3P hb3Body hb3Term
                      hfb4 hb4Phis hb4Body hb4Term houtS hndU hinc (Bool.and_eq_true _ _ |>.mp hcapOk).1 hsetLenOk
                      hrel hsucc hobj hnoObj hnoHeap hnoWr hwr2 hld2 hcell hrun
                  obtain ⟨_, hhostRds, hrdsLt⟩ := StRel.returnDataSize (regionLen := regionLen) (creations := creations) (I := I) hrel
                  have hcapBody : (nBodyOf P capN).isSome = true := by
                    have h2 := (Bool.and_eq_true _ _ |>.mp hcapOk).2
                    unfold sliceFieldLoadNOk at h2
                    cases hbC : nBodyOf P capN <;> simp [hbC] at h2; rfl
                  have hsetLenBody : (nBodyOf P setLenN).isSome = true := by
                    unfold setLenOk bodyOf at hsetLenOk
                    cases huS : S.module.func? setLenU <;> cases hbS : nBodyOf P setLenN <;> simp [huS, hbS] at hsetLenOk
                    rfl
                  exact ⟨hretO, hobj', hne', hreq',
                    finishRawCallN_sound hbN hInN hct1 h0N h2N h3N hblk2Par hst0N htm0N hst2N htm2N hp3N hst3N htm3N
                      hndN hn3 hn4 hn5 hn6 hn7 hn8 hn11 hn12 hn13 hp0N hn14 hn15 hn16 hn17
                      hrdsOk hcallR hf3 hpth5 hcallC hsc6 hn6Ty hscTy hn4Ty hopL hopR hopCond ha2
                      hpth11 hcallC' hf12 ha3 hfp0 hcallS hf0 hfields hnret
                      hhostRds hrdsLt hcell hcapBody (sliceFieldLoadN_sound (Bool.and_eq_true _ _ |>.mp hcapOk).2 hcell rfl)
                      hsetLenBody hretSL,
                    hrel'⟩

private theorem hbody_inst_exit {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {s : Fe.Sonatina.H.HStmt} {rest : List Fe.Sonatina.H.HStmt} {st : Fe.Sonatina.H.State}
    {out : Fe.Sonatina.H.BOut} {e : Exit World}
    (hbd : ExecBody S I env (s :: rest) st out)
    (hi : stepInst S.ctx I env st s.inst = .exit e) :
    out = .halt (.ends (.error e)) := by
  cases hbd with
  | exit hi' => rw [hi] at hi'; cases hi'; rfl
  | step hi' _ _ => rw [hi] at hi'; cases hi'
  | ub hi' => rw [hi] at hi'; cases hi'
  | alloca hs _ _ _ _ _ => rw [hs] at hi; cases hi
  | objAlloc hs _ _ _ _ _ => rw [hs] at hi; cases hi
  | call hs _ _ _ _ => rw [hs] at hi; cases hi
  | callHalt hs _ _ => rw [hs] at hi; cases hi
  | malloc hs _ _ _ _ _ => rw [hs] at hi; cases hi
  | exhausted hs _ => rw [hs] at hi; cases hi

private theorem hbody_inst_diverge {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {s : Fe.Sonatina.H.HStmt} {rest : List Fe.Sonatina.H.HStmt} {st : Fe.Sonatina.H.State}
    {out : Fe.Sonatina.H.BOut}
    (hbd : ExecBody S I env (s :: rest) st out)
    (hi : stepInst S.ctx I env st s.inst = .diverge) : False := by
  cases hbd with
  | exit hi' => rw [hi] at hi'; cases hi'
  | step hi' _ _ => rw [hi] at hi'; cases hi'
  | ub hi' => rw [hi] at hi'; cases hi'
  | alloca hs _ _ _ _ _ => rw [hs] at hi; cases hi
  | objAlloc hs _ _ _ _ _ => rw [hs] at hi; cases hi
  | call hs _ _ _ _ => rw [hs] at hi; cases hi
  | callHalt hs _ _ => rw [hs] at hi; cases hi
  | malloc hs _ _ _ _ _ => rw [hs] at hi; cases hi
  | exhausted hs _ => rw [hs] at hi; cases hi

/-! ## 3. `std::evm::effects::Call::raw_call` (`rawCall_sound`) & `memBufferDropZeroN_sound` -/

private theorem hbody_nil {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {st : Fe.Sonatina.H.State} {out : BOut}
    (h : ExecBody S I env [] st out) : out = .cont env st := by
  cases h; rfl

private theorem list_beq_field_singleton {l : List Fe.IR.Step} {k : Nat}
    (h : (l == [Fe.IR.Step.field k]) = true) : l = [Fe.IR.Step.field k] := by
  cases l with
  | nil => simp at h
  | cons a rest =>
    cases rest with
    | cons _ _ => simp at h
    | nil =>
      have ha : (a == Fe.IR.Step.field k) = true := by
        simpa [List.beq_cons_cons] using h
      cases a with
      | field n =>
        have hnk : (n == k) = true := ha
        rw [beq_iff_eq] at hnk; subst hnk; rfl
      | index _ => cases ha
      | variantField _ _ => cases ha
      | entry _ => cases ha

private theorem rawCallU_prefix {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {addr gas wei slBlk bufBlk weiCid : Nat}
    {weiPath : List CellStep} {weiX : Value} {slPtrVal bufPtrVal : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {s : InterpState} {w : World}
    {a0 a1 a2 a3 a4 v7 v9 v11 v12 v14 v15 v17 v18 v19 v20 : Nat}
    {outS asWeiU slicePtrU sliceLenU bufPtrU capU finishU : String}
    {asWeiN slicePtrN sliceLenN bufPtrN capN : FuncId}
    {b1 : HBlock} {out : Fe.Sonatina.H.BOut}
    (hb1B : b1.body = [
      ⟨[(v7, .int 256)], .extractConst (.var a0) 0⟩,
      ⟨[(v9, .int 256)], .base (.call asWeiU [.var a2])⟩,
      ⟨[(v11, .int 256)], .base (.call slicePtrU [.var a3])⟩,
      ⟨[(v12, .int 256)], .base (.call sliceLenU [.var a3])⟩,
      ⟨[(v14, .int 256)], .base (.call bufPtrU [.var a4])⟩,
      ⟨[(v15, .int 256)], .base (.call capU [.var a4])⟩,
      ⟨[(v17, .int 256)], .base (.evm .call [.var a1, .var v7, .var v9, .var v11, .var v12, .var v14, .var v15])⟩,
      ⟨[(v18, .int 1)], .base (.cmp .eq (.var v17) (.imm 256 0))⟩,
      ⟨[(v19, .int 1)], .base (.isZero (.var v18))⟩,
      ⟨[(v20, .struct outS)], .base (.call finishU [.var v19, .var a4])⟩])
    (hndU : [a0, a1, a2, a3, a4, v7, v9, v11, v12, v14, v15, v17, v18, v19, v20].Nodup)
    (hasWeiOk : asWeiOk P S.module asWeiU asWeiN = true)
    (hslPtrOk : sliceFieldLoadOk P S.module slicePtrU slicePtrN 0 = true)
    (hslLenOk : sliceFieldLoadOk P S.module sliceLenU sliceLenN 1 = true)
    (hbfPtrOk : memBufFieldLoadOk P S.module bufPtrU bufPtrN 0 = true)
    (hcapOk : memBufFieldLoadOk P S.module capU capN 2 = true)
    (hwei : wei < 2 ^ 256)
    (hslObj : ObjBlock st slBlk 64)
    (hslWr0 : (st.cellsAt slBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hslLd0 : st.load slBlk 0 (.int 256) = some slPtrVal) (hslFit0 : slPtrVal.fits (.int 256) = true)
    (hslWr1 : (st.cellsAt slBlk 32 32).all Fe.Sonatina.H.MByte.written = true)
    (hslLd1 : st.load slBlk 32 (.int 256) = some (.int 256 0))
    (hbfObj : ObjBlock st bufBlk 96)
    (hbfWr0 : (st.cellsAt bufBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hbfLd0 : st.load bufBlk 0 (.int 256) = some bufPtrVal)
    (hbfWr2 : (st.cellsAt bufBlk 64 32).all Fe.Sonatina.H.MByte.written = true)
    (hbfLd2 : st.load bufBlk 64 (.int 256) = some (.int 256 0))
    (hweiCell : s.cells[weiCid]? = some (some weiX)) (hweiGet : weiX.get weiPath = .ok (.agg #[.int wei]))
    (hbd : ExecBody S I
      (((((({} : HEnv).insert a0 (.agg [.int 256 addr])).insert a1 (.int 256 gas)).insert a2 (.agg [.int 256 wei])).insert
        a3 (.ptr slBlk 0)).insert a4 (.ptr bufBlk 0))
      b1.body st out) :
    let env0 : HEnv :=
      ((((({} : HEnv).insert a0 (.agg [.int 256 addr])).insert a1 (.int 256 gas)).insert a2 (.agg [.int 256 wei])).insert
        a3 (.ptr slBlk 0)).insert a4 (.ptr bufBlk 0)
    let env6 : HEnv := (((((env0.insert v7 (.int 256 addr)).insert v9 (.int 256 wei)).insert v11 slPtrVal).insert
      v12 (.int 256 0)).insert v14 bufPtrVal).insert v15 (.int 256 0)
    (∀ rW, ReturnsTo P (specHost regionLen creations) I asWeiN #[.ref (.cell weiCid weiPath)] #[] rW s w (.int wei) s w) ∧
    ExecBody S I env6 [
      ⟨[(v17, .int 256)], .base (.evm .call [.var a1, .var v7, .var v9, .var v11, .var v12, .var v14, .var v15])⟩,
      ⟨[(v18, .int 1)], .base (.cmp .eq (.var v17) (.imm 256 0))⟩,
      ⟨[(v19, .int 1)], .base (.isZero (.var v18))⟩,
      ⟨[(v20, .struct outS)], .base (.call finishU [.var v19, .var a4])⟩] st out := by
  intro env0 env6
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndU
  have ha0_0 : env0[a0]? = some (.agg [.int 256 addr]) := by
    simp only [env0]
    rw [env_insert_ne (Ne.symm hndU.1.2.2.2.1), env_insert_ne (Ne.symm hndU.1.2.2.1),
      env_insert_ne (Ne.symm hndU.1.2.1), env_insert_ne (Ne.symm hndU.1.1)]; simp
  have ha2_0 : env0[a2]? = some (.agg [.int 256 wei]) := by
    simp only [env0]
    rw [env_insert_ne (Ne.symm hndU.2.2.1.2.1), env_insert_ne (Ne.symm hndU.2.2.1.1)]; simp
  have ha3_0 : env0[a3]? = some (.ptr slBlk 0) := by
    simp only [env0]; rw [env_insert_ne (Ne.symm hndU.2.2.2.1.1)]; simp
  have ha4_0 : env0[a4]? = some (.ptr bufBlk 0) := by simp [env0]
  rw [hb1B] at hbd
  have hst0 : stepInst S.ctx I env0 st (.extractConst (.var a0) 0) = .ok [.int 256 addr] st := by
    simp [stepInst, evalOp, ha0_0]
  obtain ⟨_, hbv7, hbd1⟩ := hbody_inst_ok hbd hst0
  have := bindVals_one_insert hbv7; subst this
  have ha2_1 : (env0.insert v7 (.int 256 addr))[a2]? = some (.agg [.int 256 wei]) := by
    rw [env_insert_ne (Ne.symm hndU.2.2.1.2.2.1)]; exact ha2_0
  have hargsW : ([Fe.Sonatina.Operand.var a2]).mapM (evalOp (env0.insert v7 (.int 256 addr))) =
      some [.agg [.int 256 wei]] := by simp [evalOp, ha2_1]
  rcases hbody_call_step hbd1 hargsW with ⟨_, _, _, hcallW, hbv9, hbd2⟩ | ⟨_, hcallW, _⟩
  · have hwOk := (asWei_sound (regionLen := regionLen) (creations := creations) (w := w) (rest := []) hasWeiOk hwei hweiCell hweiGet hcallW).1
    cases hwOk
    have hasWeiRet : ∀ rW, ReturnsTo P (specHost regionLen creations) I asWeiN #[.ref (.cell weiCid weiPath)] #[] rW s w (.int wei) s w :=
      fun rW => (asWei_sound (regionLen := regionLen) (creations := creations) (w := w) (rest := rW) hasWeiOk hwei hweiCell hweiGet hcallW).2
    have := bindVals_one_insert hbv9; subst this
    have ha3_2 : ((env0.insert v7 (.int 256 addr)).insert v9 (.int 256 wei))[a3]? = some (.ptr slBlk 0) := by
      rw [env_insert_ne (Ne.symm hndU.2.2.2.1.2.2.1), env_insert_ne (Ne.symm hndU.2.2.2.1.2.1)]; exact ha3_0
    have hargsSP : ([Fe.Sonatina.Operand.var a3]).mapM (evalOp ((env0.insert v7 (.int 256 addr)).insert v9 (.int 256 wei))) =
        some [.ptr slBlk 0] := by simp [evalOp, ha3_2]
    rcases hbody_call_step hbd2 hargsSP with ⟨_, _, _, hcallSP, hbv11, hbd3⟩ | ⟨_, hcallSP, _⟩
    · have hspOk := sliceFieldLoadU_sound (Bool.and_eq_true _ _ |>.mp hslPtrOk).1 (.inl rfl) hslObj hslWr0 hslLd0 hslFit0 hcallSP
      cases hspOk
      have := bindVals_one_insert hbv11; subst this
      have ha3_3 : (((env0.insert v7 (.int 256 addr)).insert v9 (.int 256 wei)).insert v11 slPtrVal)[a3]? = some (.ptr slBlk 0) := by
        rw [env_insert_ne (Ne.symm hndU.2.2.2.1.2.2.2.1)]; exact ha3_2
      have hargsSL : ([Fe.Sonatina.Operand.var a3]).mapM (evalOp (((env0.insert v7 (.int 256 addr)).insert v9 (.int 256 wei)).insert v11 slPtrVal)) =
          some [.ptr slBlk 0] := by simp [evalOp, ha3_3]
      rcases hbody_call_step hbd3 hargsSL with ⟨_, _, _, hcallSL, hbv12, hbd4⟩ | ⟨_, hcallSL, _⟩
      · have hslOk := sliceFieldLoadU_sound (Bool.and_eq_true _ _ |>.mp hslLenOk).1 (.inr rfl) hslObj hslWr1 hslLd1 (by simp [Fe.Sonatina.H.Val.fits]) hcallSL
        cases hslOk
        have := bindVals_one_insert hbv12; subst this
        have ha4_4 : ((((env0.insert v7 (.int 256 addr)).insert v9 (.int 256 wei)).insert v11 slPtrVal).insert v12 (.int 256 0))[a4]? =
            some (.ptr bufBlk 0) := by
          rw [env_insert_ne (Ne.symm hndU.2.2.2.2.1.2.2.2.1), env_insert_ne (Ne.symm hndU.2.2.2.2.1.2.2.1),
            env_insert_ne (Ne.symm hndU.2.2.2.2.1.2.1), env_insert_ne (Ne.symm hndU.2.2.2.2.1.1)]; exact ha4_0
        have hargsBP : ([Fe.Sonatina.Operand.var a4]).mapM (evalOp ((((env0.insert v7 (.int 256 addr)).insert v9 (.int 256 wei)).insert v11 slPtrVal).insert v12 (.int 256 0))) =
            some [.ptr bufBlk 0] := by simp [evalOp, ha4_4]
        rcases hbody_call_step hbd4 hargsBP with ⟨_, _, _, hcallBP, hbv14, hbd5⟩ | ⟨_, hcallBP, _⟩
        · have hbpOk := memBufFieldLoadU_sound (Bool.and_eq_true _ _ |>.mp hbfPtrOk).1 (.inl rfl) hbfObj hbfWr0 hbfLd0 hcallBP
          cases hbpOk
          have := bindVals_one_insert hbv14; subst this
          have ha4_5 : (((((env0.insert v7 (.int 256 addr)).insert v9 (.int 256 wei)).insert v11 slPtrVal).insert v12 (.int 256 0)).insert v14 bufPtrVal)[a4]? =
              some (.ptr bufBlk 0) := by
            rw [env_insert_ne (Ne.symm hndU.2.2.2.2.1.2.2.2.2.1)]; exact ha4_4
          have hargsC : ([Fe.Sonatina.Operand.var a4]).mapM (evalOp (((((env0.insert v7 (.int 256 addr)).insert v9 (.int 256 wei)).insert v11 slPtrVal).insert v12 (.int 256 0)).insert v14 bufPtrVal)) =
              some [.ptr bufBlk 0] := by simp [evalOp, ha4_5]
          rcases hbody_call_step hbd5 hargsC with ⟨_, _, _, hcallC, hbv15, hbd6⟩ | ⟨_, hcallC, _⟩
          · have hcOk := memBufFieldLoadU_sound (Bool.and_eq_true _ _ |>.mp hcapOk).1 (.inr (.inr rfl)) hbfObj hbfWr2 hbfLd2 hcallC
            cases hcOk
            have := bindVals_one_insert hbv15; subst this
            exact ⟨hasWeiRet, hbd6⟩
          · have hcOk := memBufFieldLoadU_sound (Bool.and_eq_true _ _ |>.mp hcapOk).1 (.inr (.inr rfl)) hbfObj hbfWr2 hbfLd2 hcallC
            cases hcOk
        · have hbpOk := memBufFieldLoadU_sound (Bool.and_eq_true _ _ |>.mp hbfPtrOk).1 (.inl rfl) hbfObj hbfWr0 hbfLd0 hcallBP
          cases hbpOk
      · have hslOk := sliceFieldLoadU_sound (Bool.and_eq_true _ _ |>.mp hslLenOk).1 (.inr rfl) hslObj hslWr1 hslLd1 (by simp [Fe.Sonatina.H.Val.fits]) hcallSL
        cases hslOk
    · have hspOk := sliceFieldLoadU_sound (Bool.and_eq_true _ _ |>.mp hslPtrOk).1 (.inl rfl) hslObj hslWr0 hslLd0 hslFit0 hcallSP
      cases hspOk
  · have hwOk := (asWei_sound (regionLen := regionLen) (creations := creations) (w := w) (rest := []) hasWeiOk hwei hweiCell hweiGet hcallW).1
    cases hwOk

private theorem rawCallU_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {addr gas wei slBlk bufBlk weiCid bufCid slAddr bufAddr : Nat}
    {weiPath : List CellStep} {weiX : Value} {slPtrVal bufPtrVal : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut} {G : W} {s : InterpState} {w : World}
    {a0 a1 a2 a3 a4 v7 v9 v11 v12 v14 v15 v17 v18 v19 v20 : Nat}
    {addrS weiS sliceS bufS outS asWeiU slicePtrU sliceLenU bufPtrU capU finishU : String}
    {asWeiN slicePtrN sliceLenN bufPtrN capN finishN : FuncId}
    {b1 : HBlock}
    (hu : uSingleBlock? S.module gU = some ([(a0, .struct addrS), (a1, .int 256), (a2, .struct weiS),
      (a3, .objRef (.struct sliceS)), (a4, .objRef (.struct bufS))], b1))
    (hb1B : b1.body = [
      ⟨[(v7, .int 256)], .extractConst (.var a0) 0⟩,
      ⟨[(v9, .int 256)], .base (.call asWeiU [.var a2])⟩,
      ⟨[(v11, .int 256)], .base (.call slicePtrU [.var a3])⟩,
      ⟨[(v12, .int 256)], .base (.call sliceLenU [.var a3])⟩,
      ⟨[(v14, .int 256)], .base (.call bufPtrU [.var a4])⟩,
      ⟨[(v15, .int 256)], .base (.call capU [.var a4])⟩,
      ⟨[(v17, .int 256)], .base (.evm .call [.var a1, .var v7, .var v9, .var v11, .var v12, .var v14, .var v15])⟩,
      ⟨[(v18, .int 1)], .base (.cmp .eq (.var v17) (.imm 256 0))⟩,
      ⟨[(v19, .int 1)], .base (.isZero (.var v18))⟩,
      ⟨[(v20, .struct outS)], .base (.call finishU [.var v19, .var a4])⟩])
    (hb1T : b1.term = .base (.ret [.var v20]))
    (hndU : [a0, a1, a2, a3, a4, v7, v9, v11, v12, v14, v15, v17, v18, v19, v20].Nodup)
    (hasWeiOk : asWeiOk P S.module asWeiU asWeiN = true)
    (hslPtrOk : sliceFieldLoadOk P S.module slicePtrU slicePtrN 0 = true)
    (hslLenOk : sliceFieldLoadOk P S.module sliceLenU sliceLenN 1 = true)
    (hbfPtrOk : memBufFieldLoadOk P S.module bufPtrU bufPtrN 0 = true)
    (hcapOk : memBufFieldLoadOk P S.module capU capN 2 = true)
    (hfinOk : finishRawCallOk P S.module finishU finishN = true)
    (hrel : StRel G s w st)
    (hwei : wei < 2 ^ 256)
    (hslObj : ObjBlock st slBlk 64)
    (hslWr0 : (st.cellsAt slBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hslLd0 : st.load slBlk 0 (.int 256) = some slPtrVal) (hslFit0 : slPtrVal.fits (.int 256) = true)
    (hslSc : slPtrVal.isScalar = true)
    (hslWr1 : (st.cellsAt slBlk 32 32).all Fe.Sonatina.H.MByte.written = true)
    (hslLd1 : st.load slBlk 32 (.int 256) = some (.int 256 0))
    (hbfObj : ObjBlock st bufBlk 96)
    (hnoObj : ∀ e ∈ G.objs, e.block ≠ bufBlk)
    (hnoHeap : ∀ e ∈ G.heap, e.block ≠ bufBlk)
    (hnoWr : ∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ bufBlk)
    (hbfWr0 : (st.cellsAt bufBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hbfLd0 : st.load bufBlk 0 (.int 256) = some bufPtrVal) (hbfSc : bufPtrVal.isScalar = true)
    (hbfWr2 : (st.cellsAt bufBlk 64 32).all Fe.Sonatina.H.MByte.written = true)
    (hbfLd2 : st.load bufBlk 64 (.int 256) = some (.int 256 0))
    (hweiCell : s.cells[weiCid]? = some (some weiX)) (hweiGet : weiX.get weiPath = .ok (.agg #[.int wei]))
    (hbfCell : s.cells[bufCid]? = some (some (.agg #[.ptr bufAddr, .int 0, .int 0])))
    (hrun : ExecFunc S I gU [.agg [.int 256 addr], .int 256 gas, .agg [.int 256 wei], .ptr slBlk 0, .ptr bufBlk 0] st o) :
    (∀ rW, ReturnsTo P (specHost regionLen creations) I asWeiN #[.ref (.cell weiCid weiPath)] #[] rW s w (.int wei) s w) ∧
    ((o = .halt (.ends (.error .static)) ∧
      ((specHost regionLen creations).messageCall .call #[gas, addr, wei, slAddr, 0, bufAddr, 0]).exec I w =
        some (.error .static)) ∨
    (∃ (z : Nat) (w' : World) (st' : Fe.Sonatina.H.State),
      (z = 0 ∨ z = 1) ∧
      ((specHost regionLen creations).messageCall .call #[gas, addr, wei, slAddr, 0, bufAddr, 0]).exec I w =
        some (.ok (some z, w')) ∧
      (let succBool := decide ((z : Int) != 0)
       let rds := (UInt256.ofNat w'.returnData.size).toNat
       let s' := { s with cells := s.cells.set bufCid (some (.agg #[.ptr bufAddr, .int 0, .int 0])) (Array.getElem?_eq_some_iff.mp hbfCell).1 }
       o = .ret [.agg [.int 1 z, .int 256 rds]] st' ∧
       (∀ rF, ReturnsTo P (specHost regionLen creations) I finishN #[.bool succBool, .ref (.cell bufCid [])] #[] rF s w'
         (.agg #[.bool succBool, .int rds]) s' w') ∧
       StRel G s w' st'))) := by
  obtain ⟨env0, hbv0, hresU⟩ := uSingleBlock_ret hu hb1T hrun
  have henv0Eq : env0 =
      ((((({} : HEnv).insert a0 (.agg [.int 256 addr])).insert a1 (.int 256 gas)).insert a2 (.agg [.int 256 wei])).insert
        a3 (.ptr slBlk 0)).insert a4 (.ptr bufBlk 0) := by
    unfold bindVals at hbv0
    split at hbv0; swap; · cases hbv0
    simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil, Option.some.injEq] at hbv0
    exact hbv0.symm
  subst henv0Eq
  let env0 : HEnv :=
    ((((({} : HEnv).insert a0 (.agg [.int 256 addr])).insert a1 (.int 256 gas)).insert a2 (.agg [.int 256 wei])).insert
      a3 (.ptr slBlk 0)).insert a4 (.ptr bufBlk 0)
  let env6 : HEnv := (((((env0.insert v7 (.int 256 addr)).insert v9 (.int 256 wei)).insert v11 slPtrVal).insert
    v12 (.int 256 0)).insert v14 bufPtrVal).insert v15 (.int 256 0)
  have hpref : ∀ out, ExecBody S I env0 b1.body st out →
      (∀ rW, ReturnsTo P (specHost regionLen creations) I asWeiN #[.ref (.cell weiCid weiPath)] #[] rW s w (.int wei) s w) ∧
      ExecBody S I env6 [
        ⟨[(v17, .int 256)], .base (.evm .call [.var a1, .var v7, .var v9, .var v11, .var v12, .var v14, .var v15])⟩,
        ⟨[(v18, .int 1)], .base (.cmp .eq (.var v17) (.imm 256 0))⟩,
        ⟨[(v19, .int 1)], .base (.isZero (.var v18))⟩,
        ⟨[(v20, .struct outS)], .base (.call finishU [.var v19, .var a4])⟩] st out :=
    fun _ hbd => rawCallU_prefix (regionLen := regionLen) (creations := creations) hb1B hndU
      hasWeiOk hslPtrOk hslLenOk hbfPtrOk hcapOk hwei hslObj hslWr0 hslLd0 hslFit0 hslWr1 hslLd1
      hbfObj hbfWr0 hbfLd0 hbfWr2 hbfLd2 hweiCell hweiGet hbd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndU
  have ha1_6 : env6[a1]? = some (.int 256 gas) := by
    simp only [env6, env0]
    rw [env_insert_ne (Ne.symm hndU.2.1.2.2.2.2.2.2.2.2.1), env_insert_ne (Ne.symm hndU.2.1.2.2.2.2.2.2.2.1),
      env_insert_ne (Ne.symm hndU.2.1.2.2.2.2.2.2.1), env_insert_ne (Ne.symm hndU.2.1.2.2.2.2.2.1),
      env_insert_ne (Ne.symm hndU.2.1.2.2.2.2.1), env_insert_ne (Ne.symm hndU.2.1.2.2.2.1),
      env_insert_ne (Ne.symm hndU.2.1.2.2.1), env_insert_ne (Ne.symm hndU.2.1.2.1),
      env_insert_ne (Ne.symm hndU.2.1.1)]; simp
  have hv7_6 : env6[v7]? = some (.int 256 addr) := by
    simp only [env6]
    rw [env_insert_ne (Ne.symm hndU.2.2.2.2.2.1.2.2.2.2.1), env_insert_ne (Ne.symm hndU.2.2.2.2.2.1.2.2.2.1),
      env_insert_ne (Ne.symm hndU.2.2.2.2.2.1.2.2.1), env_insert_ne (Ne.symm hndU.2.2.2.2.2.1.2.1),
      env_insert_ne (Ne.symm hndU.2.2.2.2.2.1.1)]; simp
  have hv9_6 : env6[v9]? = some (.int 256 wei) := by
    simp only [env6]
    rw [env_insert_ne (Ne.symm hndU.2.2.2.2.2.2.1.2.2.2.1), env_insert_ne (Ne.symm hndU.2.2.2.2.2.2.1.2.2.1),
      env_insert_ne (Ne.symm hndU.2.2.2.2.2.2.1.2.1), env_insert_ne (Ne.symm hndU.2.2.2.2.2.2.1.1)]; simp
  have hv11_6 : env6[v11]? = some slPtrVal := by
    simp only [env6]
    rw [env_insert_ne (Ne.symm hndU.2.2.2.2.2.2.2.1.2.2.1), env_insert_ne (Ne.symm hndU.2.2.2.2.2.2.2.1.2.1),
      env_insert_ne (Ne.symm hndU.2.2.2.2.2.2.2.1.1)]; simp
  have hv12_6 : env6[v12]? = some (.int 256 0) := by
    simp only [env6]
    rw [env_insert_ne (Ne.symm hndU.2.2.2.2.2.2.2.2.1.2.1), env_insert_ne (Ne.symm hndU.2.2.2.2.2.2.2.2.1.1)]; simp
  have hv14_6 : env6[v14]? = some bufPtrVal := by
    simp only [env6]; rw [env_insert_ne (Ne.symm hndU.2.2.2.2.2.2.2.2.2.1.1)]; simp
  have hv15_6 : env6[v15]? = some (.int 256 0) := by simp [env6]
  have ha4_6 : env6[a4]? = some (.ptr bufBlk 0) := by
    simp only [env6, env0]
    rw [env_insert_ne (Ne.symm hndU.2.2.2.2.1.2.2.2.2.2.1), env_insert_ne (Ne.symm hndU.2.2.2.2.1.2.2.2.2.1),
      env_insert_ne (Ne.symm hndU.2.2.2.2.1.2.2.2.1), env_insert_ne (Ne.symm hndU.2.2.2.2.1.2.2.1),
      env_insert_ne (Ne.symm hndU.2.2.2.2.1.2.1), env_insert_ne (Ne.symm hndU.2.2.2.2.1.1)]; simp
  have hargsEvm : ([Fe.Sonatina.Operand.var a1, .var v7, .var v9, .var v11, .var v12, .var v14, .var v15]).mapM (evalOp env6) =
      some [.int 256 gas, .int 256 addr, .int 256 wei, slPtrVal, .int 256 0, bufPtrVal, .int 256 0] := by
    simp [evalOp, ha1_6, hv7_6, hv9_6, hv11_6, hv12_6, hv14_6, hv15_6]
  have hevmStep : stepInst S.ctx I env6 st (.base (.evm .call [.var a1, .var v7, .var v9, .var v11, .var v12, .var v14, .var v15])) =
      Fe.Sonatina.H.evmH I st .call [.int 256 gas, .int 256 addr, .int 256 wei, slPtrVal, .int 256 0, bufPtrVal, .int 256 0] := by
    simp only [stepInst, hargsEvm, List.all_cons, List.all_nil, hslSc, hbfSc]; rfl
  rcases StRel.evmCall0 (regionLen := regionLen) (creations := creations) (I := I)
      (g := gas) (a := addr) (v := wei) (apW := slAddr) (rpW := bufAddr) (ap := slPtrVal) (rp := bufPtrVal) hrel with
    ⟨_, _, hresS, hsresS⟩ | ⟨hresD, _⟩ | ⟨z, w', w2', hz01, hresOk, hsresOk, hrel1⟩
  · have hevExit : stepInst S.ctx I env6 st (.base (.evm .call [.var a1, .var v7, .var v9, .var v11, .var v12, .var v14, .var v15])) = .exit .static := by
      rw [hevmStep, hresS]
    rcases hresU with ⟨_, _, _, hbd, _, _⟩ | ⟨_, hbd, rfl⟩
    · obtain ⟨_, hbd6⟩ := hpref _ hbd; have := hbody_inst_exit hbd6 hevExit; cases this
    · obtain ⟨hasWeiRet, hbd6⟩ := hpref _ hbd; have := hbody_inst_exit hbd6 hevExit; cases this
      exact ⟨hasWeiRet, .inl ⟨rfl, hsresS⟩⟩
  · have hevDiv : stepInst S.ctx I env6 st (.base (.evm .call [.var a1, .var v7, .var v9, .var v11, .var v12, .var v14, .var v15])) = .diverge := by
      rw [hevmStep, hresD]
    rcases hresU with ⟨_, _, _, hbd, _, _⟩ | ⟨_, hbd, _⟩
    · obtain ⟨_, hbd6⟩ := hpref _ hbd; exact absurd (hbody_inst_diverge hbd6 hevDiv) id
    · obtain ⟨_, hbd6⟩ := hpref _ hbd; exact absurd (hbody_inst_diverge hbd6 hevDiv) id
  · let st1 : Fe.Sonatina.H.State := { st with world := w2' }
    have hevOk : stepInst S.ctx I env6 st (.base (.evm .call [.var a1, .var v7, .var v9, .var v11, .var v12, .var v14, .var v15])) =
        .ok [.int 256 z] st1 := by rw [hevmStep, hresOk]
    let cmpBit : Nat := if z == 0 then 1 else 0
    have hcmpEq : stepInst S.ctx I (env6.insert v17 (.int 256 z)) st1 (.base (.cmp .eq (.var v17) (.imm 256 0))) =
        .ok [.int 1 cmpBit] st1 := by
      have hv17 : (env6.insert v17 (.int 256 z))[v17]? = some (.int 256 z) := by simp
      rcases hz01 with rfl | rfl <;> (simp only [stepInst, evalOp, hv17]; rfl)
    have hisZ : stepInst S.ctx I ((env6.insert v17 (.int 256 z)).insert v18 (.int 1 cmpBit)) st1
        (.base (.isZero (.var v18))) = .ok [.int 1 z] st1 := by
      have hv18 : ((env6.insert v17 (.int 256 z)).insert v18 (.int 1 cmpBit))[v18]? = some (.int 1 cmpBit) := by simp
      rcases hz01 with rfl | rfl <;> (simp only [stepInst, evalOp, hv18]; rfl)
    let env9 : HEnv := (((env6.insert v17 (.int 256 z)).insert v18 (.int 1 cmpBit)).insert v19 (.int 1 z))
    have hargsFin : ([Fe.Sonatina.Operand.var v19, .var a4]).mapM (evalOp env9) = some [.int 1 z, .ptr bufBlk 0] := by
      have hv19 : env9[v19]? = some (.int 1 z) := by simp [env9]
      have ha4_9 : env9[a4]? = some (.ptr bufBlk 0) := by
        simp only [env9]
        rw [env_insert_ne (Ne.symm hndU.2.2.2.2.1.2.2.2.2.2.2.2.2.1),
          env_insert_ne (Ne.symm hndU.2.2.2.2.1.2.2.2.2.2.2.2.1),
          env_insert_ne (Ne.symm hndU.2.2.2.2.1.2.2.2.2.2.2.1)]; exact ha4_6
      simp [evalOp, hv19, ha4_9]
    have hsucc : z = if decide ((z : Int) != 0) then 1 else 0 := by rcases hz01 with rfl | rfl <;> decide
    have htail : ∀ out, ExecBody S I env6 [
        ⟨[(v17, .int 256)], .base (.evm .call [.var a1, .var v7, .var v9, .var v11, .var v12, .var v14, .var v15])⟩,
        ⟨[(v18, .int 1)], .base (.cmp .eq (.var v17) (.imm 256 0))⟩,
        ⟨[(v19, .int 1)], .base (.isZero (.var v18))⟩,
        ⟨[(v20, .struct outS)], .base (.call finishU [.var v19, .var a4])⟩] st out →
        let st' := st1.write (.at bufBlk 32) (Fe.Sonatina.H.Val.int 256 0).cells
        let rds := (UInt256.ofNat w'.returnData.size).toNat
        out = .cont (env9.insert v20 (.agg [.int 1 z, .int 256 rds])) st' ∧
        (∀ rF, ReturnsTo P (specHost regionLen creations) I finishN
          #[.bool (decide ((z : Int) != 0)), .ref (.cell bufCid [])] #[] rF s w'
          (.agg #[.bool (decide ((z : Int) != 0)), .int rds])
          { s with cells := s.cells.set bufCid (some (.agg #[.ptr bufAddr, .int 0, .int 0])) (Array.getElem?_eq_some_iff.mp hbfCell).1 } w') ∧
        StRel G s w' st' := by
      intro out hbd6
      obtain ⟨_, hbv17, hbd7⟩ := hbody_inst_ok hbd6 hevOk
      have := bindVals_one_insert hbv17; subst this
      obtain ⟨_, hbv18, hbd8⟩ := hbody_inst_ok hbd7 hcmpEq
      have := bindVals_one_insert hbv18; subst this
      obtain ⟨_, hbv19, hbd9⟩ := hbody_inst_ok hbd8 hisZ
      have := bindVals_one_insert hbv19; subst this
      rcases hbody_call_step hbd9 hargsFin with ⟨_, _, _, hcallFin, hbv20, hbd10⟩ | ⟨_, hcallFin, _⟩
      · have hfin := finishRawCall_sound (regionLen := regionLen) (creations := creations) (rest := [])
          hfinOk hrel1 hsucc hbfObj hnoObj hnoHeap hnoWr hbfWr2 hbfLd2 hbfCell hcallFin
        cases hfin.1
        have hEnv20 := bindVals_one_insert hbv20
        have hOut := hbody_nil hbd10
        rw [hEnv20] at hOut
        exact ⟨hOut,
          fun rF => (finishRawCall_sound (regionLen := regionLen) (creations := creations) (rest := rF)
            hfinOk hrel1 hsucc hbfObj hnoObj hnoHeap hnoWr hbfWr2 hbfLd2 hbfCell hcallFin).2.2.2.2.1,
          hfin.2.2.2.2.2⟩
      · have hfin := finishRawCall_sound (regionLen := regionLen) (creations := creations) (rest := [])
          hfinOk hrel1 hsucc hbfObj hnoObj hnoHeap hnoWr hbfWr2 hbfLd2 hbfCell hcallFin
        cases hfin.1
    rcases hresU with ⟨_, _, _, hbd, htm, rfl⟩ | ⟨_, hbd, _⟩
    · obtain ⟨hasWeiRet, hbd6⟩ := hpref _ hbd
      obtain ⟨hcont, hretF, hrel'⟩ := htail _ hbd6
      injection hcont with hEnvEq hStEq
      rw [hEnvEq] at htm
      have hv20 : (env9.insert v20 (.agg [.int 1 z, .int 256 (UInt256.ofNat w'.returnData.size).toNat]))[v20]? =
          some (.agg [.int 1 z, .int 256 (UInt256.ofNat w'.returnData.size).toNat]) := by simp
      simp only [stepTerm, evalOp, List.mapM_cons, List.mapM_nil, hv20] at htm
      cases htm
      rw [hStEq]
      exact ⟨hasWeiRet, .inr ⟨z, w', _, hz01, hsresOk, rfl, hretF, hrel'⟩⟩
    · obtain ⟨_, hbd6⟩ := hpref _ hbd
      obtain ⟨hcont, _⟩ := htail _ hbd6; cases hcont

private theorem rawCallN_prefix {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gN asWeiN slicePtrN sliceLenN bufPtrN capN callN finishN : FuncId}
    {evmRef : Ref} {addrCid weiCid slCid bufCid addr gas wei slAddr bufAddr : Nat}
    {weiPath : List CellStep} {s : InterpState} {w : World} {rest : List Frame}
    {b : Body} {blk : Block}
    {sid6 n6 sid7 n7 sid8 n8 sid9 n9 sid10 n10 sid11 n11 sid12 n12 sid13 n13 sid14 n14 sid15 n15 : Nat}
    {sid16 n16 sid17 n17 sid18 n18 sid19 n19 sid20 n20 sid21 n21 sidE acc20 : Nat}
    {csW csSP csSL csBP csCap csCall csFin : String}
    {argsW argsSP argsSL argsBP argsCap argsCall argsFin : Array Fe.IR.Operand}
    {effW effSP effSL effBP effCap effCall effFin : Array Fe.IR.EffectArg}
    {pth6 pth11 pth13 pth20 : Array Fe.IR.Step} {pty6 pty11 pty13 pty20 scTy10 scTy15 : TypeId}
    {rm6 : Fe.IR.ReadMode} {sc9 sc14 opL opR f18 : Fe.IR.Operand} {c17 : Fe.IR.SConst}
    {prov20 : Option Fe.IR.AddressSpace}
    (hbN : bodyOf P gN = some b)
    (hInN : inputsShapeOk P b [isCapTy, isCapTy, isNonCapTy, isCapTy, isCapTy, isCapTy] = true)
    (hcf1 : hasCapField P b 1 0 = true) (hct5 : hasCapTarget P b 5 = true)
    (hblk0 : b.blocks[0]? = some blk)
    (hstmts : blk.statements.toList = [
      ⟨sid6, .define n6 (.load ⟨.capabilityTarget 1, pth6, pty6⟩ rm6)⟩,
      ⟨sid7, .define n7 (.call csW asWeiN argsW effW)⟩,
      ⟨sid8, .define n8 (.call csSP slicePtrN argsSP effSP)⟩,
      ⟨sid9, .define n9 (.call csSL sliceLenN argsSL effSL)⟩,
      ⟨sid10, .define n10 (.scalarCast sc9 scTy10)⟩,
      ⟨sid11, .define n11 (.makeView ⟨.capabilityTarget 5, pth11, pty11⟩ .read)⟩,
      ⟨sid12, .define n12 (.call csBP bufPtrN argsBP effBP)⟩,
      ⟨sid13, .define n13 (.makeView ⟨.capabilityTarget 5, pth13, pty13⟩ .read)⟩,
      ⟨sid14, .define n14 (.call csCap capN argsCap effCap)⟩,
      ⟨sid15, .define n15 (.scalarCast sc14 scTy15)⟩,
      ⟨sid16, .define n16 (.call csCall callN argsCall effCall)⟩,
      ⟨sid17, .define n17 (.const c17)⟩,
      ⟨sid18, .define n18 (.binary (.comp .notEq) opL opR)⟩,
      ⟨sid19, .define n19 (.forward f18)⟩,
      ⟨sid20, .define n20 (.borrow ⟨.capabilityTarget 5, pth20, pty20⟩ .mut prov20)⟩,
      ⟨sid21, .define n21 (.call csFin finishN argsFin effFin)⟩,
      ⟨sidE, .«end» acc20⟩])
    (hndN : [0, 1, 2, 3, 4, 5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21].Nodup)
    (hn6 : n6 < b.values.size) (hn7 : n7 < b.values.size) (hn8 : n8 < b.values.size) (hn9 : n9 < b.values.size)
    (hn10 : n10 < b.values.size) (hn11 : n11 < b.values.size) (hn12 : n12 < b.values.size) (hn13 : n13 < b.values.size)
    (hn14 : n14 < b.values.size) (hn15 : n15 < b.values.size)
    (hpth6 : projFieldIs pth6 0 = true)
    (hcallW : callArgsIs argsW effW [3] = true)
    (hcallSP : callArgsIs argsSP effSP [4] = true)
    (hcallSL : callArgsIs argsSL effSL [4] = true)
    (hsc9 : sc9.value = n9) (hn9Ty : (b.values[n9]?.map fun vi => Fe.Link2.isIntTy P vi.ty 256 false).getD false = true)
    (hscTy10 : Fe.Link2.isIntTy P scTy10 256 false = true)
    (hpth11 : pth11 = #[]) (hcallBP : callArgsIs argsBP effBP [n11] = true)
    (hpth13 : pth13 = #[]) (hcallCap : callArgsIs argsCap effCap [n13] = true)
    (hsc14 : sc14.value = n14) (hn14Ty : (b.values[n14]?.map fun vi => Fe.Link2.isIntTy P vi.ty 256 false).getD false = true)
    (hscTy15 : Fe.Link2.isIntTy P scTy15 256 false = true)
    (haddrCell : s.cells[addrCid]? = some (some (.agg #[.int addr])))
    (hasWeiBody : (nBodyOf P asWeiN).isSome = true)
    (hasWeiRet : ∀ r, ReturnsTo P (specHost regionLen creations) I asWeiN #[.ref (.cell weiCid weiPath)] #[] r s w (.int wei) s w)
    (hslPtrBody : (nBodyOf P slicePtrN).isSome = true)
    (hslPtrRet : ∀ r, ReturnsTo P (specHost regionLen creations) I slicePtrN #[.ref (.cell slCid [])] #[] r s w (.ptr slAddr) s w)
    (hslLenBody : (nBodyOf P sliceLenN).isSome = true)
    (hslLenRet : ∀ r, ReturnsTo P (specHost regionLen creations) I sliceLenN #[.ref (.cell slCid [])] #[] r s w (.int 0) s w)
    (hbfPtrBody : (nBodyOf P bufPtrN).isSome = true)
    (hbfPtrRet : ∀ r, ReturnsTo P (specHost regionLen creations) I bufPtrN #[.ref (.cell bufCid [])] #[] r s w (.ptr bufAddr) s w)
    (hcapBody : (nBodyOf P capN).isSome = true)
    (hcapRet : ∀ r, ReturnsTo P (specHost regionLen creations) I capN #[.ref (.cell bufCid [])] #[] r s w (.int 0) s w) :
    ∃ fr0 fr10 : Frame,
      EnterOk P (specHost regionLen creations) I gN
        #[.ref evmRef, .ref (.cell addrCid []), .int gas, .ref (.cell weiCid weiPath), .ref (.cell slCid []), .ref (.cell bufCid [])]
        #[] s w fr0 s w ∧
      Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr10 :: rest⟩ s w ∧
      NoFlags b ∧ fr10.body = b ∧ fr10.block = 0 ∧ fr10.stmt = 10 ∧ fr10.work = [] ∧
      fr10.sessions = #[] ∧ fr10.borrows = #[] ∧ fr10.pending = none ∧ fr10.env.size = b.values.size ∧
      fr10.env[2]? = some (some (.int gas)) ∧
      fr10.env[5]? = some (some (.ref (.cell bufCid []))) ∧
      fr10.env[n6]? = some (some (.int addr)) ∧
      fr10.env[n7]? = some (some (.int wei)) ∧
      fr10.env[n8]? = some (some (.ptr slAddr)) ∧
      fr10.env[n10]? = some (some (.int 0)) ∧
      fr10.env[n12]? = some (some (.ptr bufAddr)) ∧
      fr10.env[n15]? = some (some (.int 0)) := by
  unfold bodyOf nBodyOf at hbN
  cases hfn : P.funcs[gN]? with
  | none => simp [hfn] at hbN
  | some func =>
    rw [hfn] at hbN; dsimp only at hbN
    cases hfk : func.kind with
    | intrinsic _ _ _ _ => simp [hfk] at hbN
    | body ow pr dr res b' =>
      rw [hfk] at hbN; simp at hbN; subst b'
      let argv : Array Value := #[.ref evmRef, .ref (.cell addrCid []), .int gas, .ref (.cell weiCid weiPath), .ref (.cell slCid []), .ref (.cell bufCid [])]
      obtain ⟨fr0, hent, hnf, hfr0_b, hblk0', hst0, hw0, hfr0_ss, hfr0_br, hfr0_pn, hsz0, hget0⟩ :=
        enterInputsShape (host := specHost regionLen creations) (I := I) hfn hfk hInN (args := argv) rfl (by
          intro i pred ti hpi hpt hcap
          match i with
          | 0 => exact ⟨evmRef, rfl⟩
          | 1 => exact ⟨.cell addrCid [], rfl⟩
          | 2 =>
            simp at hpi; subst hpi; rcases hcap with ⟨ck, T, hck⟩; simp [isNonCapTy, hck] at hpt
          | 3 => exact ⟨.cell weiCid weiPath, rfl⟩
          | 4 => exact ⟨.cell slCid [], rfl⟩
          | 5 => exact ⟨.cell bufCid [], rfl⟩
          | i + 6 => simp at hpi) (s := s) (w := w)
      obtain ⟨vi1, ci1, si1, ck1, sty1, fs1, hvi1, hci1, hck1, hsi1, hsk1, hfi1⟩ := hasCapField_spec hcf1
      obtain ⟨vi5, ci5, ck5, inner5, hvi5, hci5, hck5⟩ := hasCapTarget_spec hct5
      simp only [List.nodup_cons, List.mem_cons, not_or] at hndN
      have hpth6Eq : pth6 = #[.field 0] := by
        unfold projFieldIs at hpth6
        have := congrArg List.toArray (list_beq_field_singleton hpth6)
        simpa [Array.toArray_toList] using this
      have harg1 : ∀ (args : Array Operand) (eff : Array EffectArg) (v : ValueId),
          callArgsIs args eff [v] = true → ∃ op, args = #[op] ∧ op.value = v ∧ eff = #[] := by
        intro args eff v hc
        unfold callArgsIs argVals at hc
        simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hc
        cases hL : args.toList with
        | nil => simp [hL] at hc
        | cons op tl =>
          cases tl with
          | cons _ _ => simp [hL] at hc
          | nil =>
            simp [hL] at hc
            exact ⟨op, by rw [← Array.toArray_toList (xs := args), hL], hc.2, hc.1⟩
      -- Phase 1a: stmts 0..4 (n6, n7, n8, n9, n10)
      obtain ⟨fr5, hs05, h5_b, h5_blk, h5_st, h5_w, h5_ss, h5_br, h5_pn, hsz5, h5_2, h5_5, h5_6, h5_7, h5_8, h5_10⟩ :
          ∃ fr5 : Frame,
            Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr5 :: rest⟩ s w ∧
            fr5.body = b ∧ fr5.block = 0 ∧ fr5.stmt = 5 ∧ fr5.work = [] ∧
            fr5.sessions = #[] ∧ fr5.borrows = #[] ∧ fr5.pending = none ∧ fr5.env.size = b.values.size ∧
            fr5.env[2]? = some (some (.int gas)) ∧
            fr5.env[5]? = some (some (.ref (.cell bufCid []))) ∧
            fr5.env[n6]? = some (some (.int addr)) ∧
            fr5.env[n7]? = some (some (.int wei)) ∧
            fr5.env[n8]? = some (some (.ptr slAddr)) ∧
            fr5.env[n10]? = some (some (.int 0)) := by
        have hs0 : blk.statements[0]? = some ⟨sid6, .define n6 (.load ⟨.capabilityTarget 1, #[.field 0], pty6⟩ rm6)⟩ := by
          rw [← Array.getElem?_toList, hstmts, hpth6Eq]; rfl
        have hs1 : blk.statements[1]? = some ⟨sid7, .define n7 (.call csW asWeiN argsW effW)⟩ := by
          rw [← Array.getElem?_toList, hstmts]; rfl
        have hs2 : blk.statements[2]? = some ⟨sid8, .define n8 (.call csSP slicePtrN argsSP effSP)⟩ := by
          rw [← Array.getElem?_toList, hstmts]; rfl
        have hs3 : blk.statements[3]? = some ⟨sid9, .define n9 (.call csSL sliceLenN argsSL effSL)⟩ := by
          rw [← Array.getElem?_toList, hstmts]; rfl
        have hs4 : blk.statements[4]? = some ⟨sid10, .define n10 (.scalarCast sc9 scTy10)⟩ := by
          rw [← Array.getElem?_toList, hstmts]; rfl
        have hS0 := Fe.Link2.steps_load_capField (P := P) (host := specHost regionLen creations) (I := I)
          (AtStmt.mk (fr := fr0) (hfr0_b ▸ hnf) (by rw [hfr0_b, hblk0']; exact hblk0) (by rw [hst0]; exact hs0) hw0)
          (by simpa [argv] using hget0 1 (by decide))
          (by rw [hfr0_b, hvi1]; rfl) hci1 hck1 haddrCell hsi1 hsk1 (Array.getElem?_eq_getElem hfi1) rfl
          (by rw [hsz0]; omega) (rest := rest) (s := s) (w := w)
        let fr1 := (fr0.setVal n6 (.int addr)).succ
        have hsz1 : fr1.env.size = b.values.size := by simp [fr1, Frame.succ, hsz0]
        obtain ⟨opW, rfl, hopW, rfl⟩ := harg1 argsW effW 3 hcallW
        have hS1 : Steps P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w ⟨(fr1.setVal n7 (.int wei)).succ :: rest⟩ s w := by
          have hmap : (#[opW] : Array Operand).mapM (fun o => fr1.value o.value) =
              (pure #[.ref (.cell weiCid weiPath)] : InterpM Fe.EVM.Env World (Array Value)) := by
            have hg : fr1.env[opW.value]? = some (some (.ref (.cell weiCid weiPath))) := by
              rw [hopW]; dsimp only [fr1, Frame.succ]; rw [setVal_env_ne hndN.2.2.2.1.2.2.1]; simpa [argv] using hget0 3 (by decide)
            simp [Frame.value, hg]
          exact steps_call_body_define
            (AtStmt.mk (fr := fr1) (hfr0_b ▸ hnf) (by simp [fr1, Frame.succ, hfr0_b, hblk0']; exact hblk0) (by simpa [fr1, Frame.succ, hst0] using hs1) rfl)
            hmap hasWeiBody (by rw [hsz1]; omega) hfr0_pn (hasWeiRet _)
        let fr2 := (fr1.setVal n7 (.int wei)).succ
        have hsz2 : fr2.env.size = b.values.size := by simp [fr2, Frame.succ, hsz1]
        obtain ⟨opSP, rfl, hopSP, rfl⟩ := harg1 argsSP effSP 4 hcallSP
        have hS2 : Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s w ⟨(fr2.setVal n8 (.ptr slAddr)).succ :: rest⟩ s w := by
          have hmap : (#[opSP] : Array Operand).mapM (fun o => fr2.value o.value) =
              (pure #[.ref (.cell slCid [])] : InterpM Fe.EVM.Env World (Array Value)) := by
            have hg : fr2.env[opSP.value]? = some (some (.ref (.cell slCid []))) := by
              rw [hopSP]; dsimp only [fr2, fr1, Frame.succ]
              rw [setVal_env_ne hndN.2.2.2.2.1.2.2.1, setVal_env_ne hndN.2.2.2.2.1.2.1]; simpa [argv] using hget0 4 (by decide)
            simp [Frame.value, hg]
          exact steps_call_body_define
            (AtStmt.mk (fr := fr2) (hfr0_b ▸ hnf) (by simp [fr2, fr1, Frame.succ, hfr0_b, hblk0']; exact hblk0) (by simpa [fr2, fr1, Frame.succ, hst0] using hs2) rfl)
            hmap hslPtrBody (by rw [hsz2]; omega) hfr0_pn (hslPtrRet _)
        let fr3 := (fr2.setVal n8 (.ptr slAddr)).succ
        have hsz3 : fr3.env.size = b.values.size := by simp [fr3, Frame.succ, hsz2]
        obtain ⟨opSL, rfl, hopSL, rfl⟩ := harg1 argsSL effSL 4 hcallSL
        have hS3 : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w ⟨(fr3.setVal n9 (.int 0)).succ :: rest⟩ s w := by
          have hmap : (#[opSL] : Array Operand).mapM (fun o => fr3.value o.value) =
              (pure #[.ref (.cell slCid [])] : InterpM Fe.EVM.Env World (Array Value)) := by
            have hg : fr3.env[opSL.value]? = some (some (.ref (.cell slCid []))) := by
              rw [hopSL]; dsimp only [fr3, fr2, fr1, Frame.succ]
              rw [setVal_env_ne hndN.2.2.2.2.1.2.2.2.1, setVal_env_ne hndN.2.2.2.2.1.2.2.1, setVal_env_ne hndN.2.2.2.2.1.2.1]
              simpa [argv] using hget0 4 (by decide)
            simp [Frame.value, hg]
          exact steps_call_body_define
            (AtStmt.mk (fr := fr3) (hfr0_b ▸ hnf) (by simp [fr3, fr2, fr1, Frame.succ, hfr0_b, hblk0']; exact hblk0) (by simpa [fr3, fr2, fr1, Frame.succ, hst0] using hs3) rfl)
            hmap hslLenBody (by rw [hsz3]; omega) hfr0_pn (hslLenRet _)
        let fr4 := (fr3.setVal n9 (.int 0)).succ
        have hsz4 : fr4.env.size = b.values.size := by simp [fr4, Frame.succ, hsz3]
        cases hvi9 : b.values[n9]? with
        | none => simp [hvi9] at hn9Ty
        | some vi9 =>
          rw [hvi9] at hn9Ty; simp only [Option.map_some, Option.getD_some] at hn9Ty
          have hS4_raw := step_define_scalarCast_int (P := P) (host := specHost regionLen creations) (I := I)
            (AtStmt.mk (fr := fr4) (hfr0_b ▸ hnf) (by simp [fr4, fr3, fr2, fr1, Frame.succ, hfr0_b, hblk0']; exact hblk0) (by simpa [fr4, fr3, fr2, fr1, Frame.succ, hst0] using hs4) rfl)
            (by rw [hsc9]; dsimp only [fr4, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz3]; omega))
            (by rw [hsc9]; simp [fr4, fr3, fr2, fr1, Frame.succ, hfr0_b, hvi9]) hn9Ty hscTy10 (by rw [hsz4]; omega)
            (rest := rest) (s := s) (w := w)
          have hS4 : StepTo P (specHost regionLen creations) I ⟨fr4 :: rest⟩ s w ⟨(fr4.setVal n10 (.int 0)).succ :: rest⟩ s w := by
            simpa [Sem.IntTy.wrap, Sem.IntTy.ofPattern, Sem.IntTy.pattern] using hS4_raw
          refine ⟨(fr4.setVal n10 (.int 0)).succ,
            hS0.trans (hS1.trans (hS2.trans (hS3.trans (.single hS4)))),
            hfr0_b, hblk0', by simp [fr4, fr3, fr2, fr1, Frame.succ, hst0], rfl, hfr0_ss, hfr0_br, hfr0_pn,
            by simp [Frame.succ, hsz4], ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only [fr4, fr3, fr2, fr1, Frame.succ]
            rw [setVal_env_ne hndN.2.2.1.2.2.2.2.2.2.2.1, setVal_env_ne hndN.2.2.1.2.2.2.2.2.2.1,
              setVal_env_ne hndN.2.2.1.2.2.2.2.2.1, setVal_env_ne hndN.2.2.1.2.2.2.2.1,
              setVal_env_ne hndN.2.2.1.2.2.2.1]; simpa [argv] using hget0 2 (by decide)
          · dsimp only [fr4, fr3, fr2, fr1, Frame.succ]
            rw [setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.2.1, setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.1,
              setVal_env_ne hndN.2.2.2.2.2.1.2.2.1, setVal_env_ne hndN.2.2.2.2.2.1.2.1,
              setVal_env_ne hndN.2.2.2.2.2.1.1]; simpa [argv] using hget0 5 (by decide)
          · dsimp only [fr4, fr3, fr2, fr1, Frame.succ]
            rw [setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.2.1, setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.1,
              setVal_env_ne hndN.2.2.2.2.2.2.1.2.1, setVal_env_ne hndN.2.2.2.2.2.2.1.1]
            exact Fe.Link2.setVal_env_self (by rw [hsz0]; omega)
          · dsimp only [fr4, fr3, fr2, Frame.succ]
            rw [setVal_env_ne hndN.2.2.2.2.2.2.2.1.2.2.1, setVal_env_ne hndN.2.2.2.2.2.2.2.1.2.1,
              setVal_env_ne hndN.2.2.2.2.2.2.2.1.1]
            exact Fe.Link2.setVal_env_self (by rw [hsz1]; omega)
          · dsimp only [fr4, fr3, Frame.succ]
            rw [setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.2.1, setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.1]
            exact Fe.Link2.setVal_env_self (by rw [hsz2]; omega)
          · dsimp only [Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz4]; omega)
      -- Phase 1b: stmts 5..9 (n11, n12, n13, n14, n15)
      have hs5 : blk.statements[5]? = some ⟨sid11, .define n11 (.makeView ⟨.capabilityTarget 5, #[], pty11⟩ .read)⟩ := by
        rw [← Array.getElem?_toList, hstmts, hpth11]; rfl
      have hs6 : blk.statements[6]? = some ⟨sid12, .define n12 (.call csBP bufPtrN argsBP effBP)⟩ := by
        rw [← Array.getElem?_toList, hstmts]; rfl
      have hs7 : blk.statements[7]? = some ⟨sid13, .define n13 (.makeView ⟨.capabilityTarget 5, #[], pty13⟩ .read)⟩ := by
        rw [← Array.getElem?_toList, hstmts, hpth13]; rfl
      have hs8 : blk.statements[8]? = some ⟨sid14, .define n14 (.call csCap capN argsCap effCap)⟩ := by
        rw [← Array.getElem?_toList, hstmts]; rfl
      have hs9 : blk.statements[9]? = some ⟨sid15, .define n15 (.scalarCast sc14 scTy15)⟩ := by
        rw [← Array.getElem?_toList, hstmts]; rfl
      have hS5 := Fe.Link2.Events.steps_makeView_capTarget (P := P) (host := specHost regionLen creations) (I := I)
        (AtStmt.mk (fr := fr5) (h5_b ▸ hnf) (by rw [h5_b, h5_blk]; exact hblk0) (by rw [h5_st]; exact hs5) h5_w)
        (by rw [h5_b]; exact hvi5) hci5 hck5 h5_5 (by rw [hsz5]; omega) (rest := rest) (s := s) (w := w)
      let fr6 := (fr5.setVal n11 (.ref (.cell bufCid []))).succ
      have hsz6 : fr6.env.size = b.values.size := by simp [fr6, Frame.succ, hsz5]
      obtain ⟨opBP, rfl, hopBP, rfl⟩ := harg1 argsBP effBP n11 hcallBP
      have hS6 : Steps P (specHost regionLen creations) I ⟨fr6 :: rest⟩ s w ⟨(fr6.setVal n12 (.ptr bufAddr)).succ :: rest⟩ s w := by
        have hmap : (#[opBP] : Array Operand).mapM (fun o => fr6.value o.value) =
            (pure #[.ref (.cell bufCid [])] : InterpM Fe.EVM.Env World (Array Value)) := by
          have hg : fr6.env[opBP.value]? = some (some (.ref (.cell bufCid []))) := by
            rw [hopBP]; dsimp only [fr6, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz5]; omega)
          simp [Frame.value, hg]
        exact steps_call_body_define
          (AtStmt.mk (fr := fr6) (h5_b ▸ hnf) (by simp [fr6, Frame.succ, h5_b, h5_blk]; exact hblk0) (by simpa [fr6, Frame.succ, h5_st] using hs6) rfl)
          hmap hbfPtrBody (by rw [hsz6]; omega) h5_pn (hbfPtrRet _)
      let fr7 := (fr6.setVal n12 (.ptr bufAddr)).succ
      have hsz7 : fr7.env.size = b.values.size := by simp [fr7, Frame.succ, hsz6]
      have h5_fr7 : fr7.env[5]? = some (some (.ref (.cell bufCid []))) := by
        dsimp only [fr7, fr6, Frame.succ]
        rw [setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.2.2.2.1, setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.2.2.1]; exact h5_5
      have hS7 := Fe.Link2.Events.steps_makeView_capTarget (P := P) (host := specHost regionLen creations) (I := I)
        (AtStmt.mk (fr := fr7) (h5_b ▸ hnf) (by simp [fr7, fr6, Frame.succ, h5_b, h5_blk]; exact hblk0) (by simpa [fr7, fr6, Frame.succ, h5_st] using hs7) rfl)
        (by rw [show fr7.body = b from h5_b]; exact hvi5) hci5 hck5 h5_fr7 (by rw [hsz7]; omega) (rest := rest) (s := s) (w := w)
      let fr8 := (fr7.setVal n13 (.ref (.cell bufCid []))).succ
      have hsz8 : fr8.env.size = b.values.size := by simp [fr8, Frame.succ, hsz7]
      obtain ⟨opCap, rfl, hopCap, rfl⟩ := harg1 argsCap effCap n13 hcallCap
      have hS8 : Steps P (specHost regionLen creations) I ⟨fr8 :: rest⟩ s w ⟨(fr8.setVal n14 (.int 0)).succ :: rest⟩ s w := by
        have hmap : (#[opCap] : Array Operand).mapM (fun o => fr8.value o.value) =
            (pure #[.ref (.cell bufCid [])] : InterpM Fe.EVM.Env World (Array Value)) := by
          have hg : fr8.env[opCap.value]? = some (some (.ref (.cell bufCid []))) := by
            rw [hopCap]; dsimp only [fr8, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz7]; omega)
          simp [Frame.value, hg]
        exact steps_call_body_define
          (AtStmt.mk (fr := fr8) (h5_b ▸ hnf) (by simp [fr8, fr7, fr6, Frame.succ, h5_b, h5_blk]; exact hblk0) (by simpa [fr8, fr7, fr6, Frame.succ, h5_st] using hs8) rfl)
          hmap hcapBody (by rw [hsz8]; omega) h5_pn (hcapRet _)
      let fr9 := (fr8.setVal n14 (.int 0)).succ
      have hsz9 : fr9.env.size = b.values.size := by simp [fr9, Frame.succ, hsz8]
      cases hvi14 : b.values[n14]? with
      | none => simp [hvi14] at hn14Ty
      | some vi14 =>
        rw [hvi14] at hn14Ty; simp only [Option.map_some, Option.getD_some] at hn14Ty
        have hS9_raw := step_define_scalarCast_int (P := P) (host := specHost regionLen creations) (I := I)
          (AtStmt.mk (fr := fr9) (h5_b ▸ hnf) (by simp [fr9, fr8, fr7, fr6, Frame.succ, h5_b, h5_blk]; exact hblk0) (by simpa [fr9, fr8, fr7, fr6, Frame.succ, h5_st] using hs9) rfl)
          (by rw [hsc14]; dsimp only [fr9, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz8]; omega))
          (by rw [hsc14]; simp [fr9, fr8, fr7, fr6, Frame.succ, h5_b, hvi14]) hn14Ty hscTy15 (by rw [hsz9]; omega)
          (rest := rest) (s := s) (w := w)
        have hS9 : StepTo P (specHost regionLen creations) I ⟨fr9 :: rest⟩ s w ⟨(fr9.setVal n15 (.int 0)).succ :: rest⟩ s w := by
          simpa [Sem.IntTy.wrap, Sem.IntTy.ofPattern, Sem.IntTy.pattern] using hS9_raw
        refine ⟨fr0, (fr9.setVal n15 (.int 0)).succ, hent,
          hs05.trans (hS5.trans (hS6.trans (hS7.trans (hS8.trans (.single hS9))))),
          hnf, h5_b, h5_blk, by simp [fr9, fr8, fr7, fr6, Frame.succ, h5_st], rfl, h5_ss, h5_br, h5_pn,
          by simp [Frame.succ, hsz9], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [fr9, fr8, fr7, fr6, Frame.succ]
          rw [setVal_env_ne hndN.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1, setVal_env_ne hndN.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.1.2.2.2.2.2.2.2.2.2.2.1, setVal_env_ne hndN.2.2.1.2.2.2.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.1.2.2.2.2.2.2.2.2.1]; exact h5_2
        · dsimp only [fr9, fr8, fr7, fr6, Frame.succ]
          rw [setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1, setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.2.2.2.2.1, setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.2.2.1]; exact h5_5
        · dsimp only [fr9, fr8, fr7, fr6, Frame.succ]
          rw [setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1, setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.2.2.2.2.1, setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.2.2.2.1.2.2.2.2.1]; exact h5_6
        · dsimp only [fr9, fr8, fr7, fr6, Frame.succ]
          rw [setVal_env_ne hndN.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1, setVal_env_ne hndN.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.2.2.2.2.1.2.2.2.2.2.1, setVal_env_ne hndN.2.2.2.2.2.2.2.1.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.2.2.2.2.1.2.2.2.1]; exact h5_7
        · dsimp only [fr9, fr8, fr7, fr6, Frame.succ]
          rw [setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1, setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.2.2.2.2.1, setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.2.2.2.1,
            setVal_env_ne hndN.2.2.2.2.2.2.2.2.1.2.2.1]; exact h5_8
        · dsimp only [fr9, fr8, fr7, fr6, Frame.succ]
          rw [setVal_env_ne hndN.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1, setVal_env_ne hndN.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1,
            setVal_env_ne hndN.2.2.2.2.2.2.2.2.2.2.1.2.2.1, setVal_env_ne hndN.2.2.2.2.2.2.2.2.2.2.1.2.1,
            setVal_env_ne hndN.2.2.2.2.2.2.2.2.2.2.1.1]; exact h5_10
        · dsimp only [fr9, fr8, fr7, Frame.succ]
          rw [setVal_env_ne hndN.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1, setVal_env_ne hndN.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1,
            setVal_env_ne hndN.2.2.2.2.2.2.2.2.2.2.2.2.1.1]
          exact Fe.Link2.setVal_env_self (by rw [hsz6]; omega)
        · dsimp only [Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz9]; omega)

private theorem rawCallN_suffix {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {callN finishN : FuncId}
    {bufCid addr gas wei slAddr bufAddr : Nat}
    {fr10 : Frame} {s s' : InterpState} {w : World} {rest : List Frame}
    {b : Body} {blk : Block}
    {sid6 n6 sid7 n7 sid8 n8 sid9 n9 sid10 n10 sid11 n11 sid12 n12 sid13 n13 sid14 n14 sid15 n15 : Nat}
    {sid16 n16 sid17 n17 sid18 n18 sid19 n19 sid20 n20 sid21 n21 sidE acc20 : Nat}
    {csW csSP csSL csBP csCap csCall csFin : String}
    {asWeiN slicePtrN sliceLenN bufPtrN capN : FuncId}
    {argsW argsSP argsSL argsBP argsCap argsCall argsFin : Array Fe.IR.Operand}
    {effW effSP effSL effBP effCap effCall effFin : Array Fe.IR.EffectArg}
    {pth6 pth11 pth13 pth20 : Array Fe.IR.Step} {pty6 pty11 pty13 pty20 scTy10 scTy15 : TypeId}
    {rm6 : Fe.IR.ReadMode} {sc9 sc14 opL opR f18 nret : Fe.IR.Operand} {c17 : Fe.IR.SConst}
    {prov20 : Option Fe.IR.AddressSpace}
    (hct5 : hasCapTarget P b 5 = true)
    (hblk0 : b.blocks[0]? = some blk)
    (hstmts : blk.statements.toList = [
      ⟨sid6, .define n6 (.load ⟨.capabilityTarget 1, pth6, pty6⟩ rm6)⟩,
      ⟨sid7, .define n7 (.call csW asWeiN argsW effW)⟩,
      ⟨sid8, .define n8 (.call csSP slicePtrN argsSP effSP)⟩,
      ⟨sid9, .define n9 (.call csSL sliceLenN argsSL effSL)⟩,
      ⟨sid10, .define n10 (.scalarCast sc9 scTy10)⟩,
      ⟨sid11, .define n11 (.makeView ⟨.capabilityTarget 5, pth11, pty11⟩ .read)⟩,
      ⟨sid12, .define n12 (.call csBP bufPtrN argsBP effBP)⟩,
      ⟨sid13, .define n13 (.makeView ⟨.capabilityTarget 5, pth13, pty13⟩ .read)⟩,
      ⟨sid14, .define n14 (.call csCap capN argsCap effCap)⟩,
      ⟨sid15, .define n15 (.scalarCast sc14 scTy15)⟩,
      ⟨sid16, .define n16 (.call csCall callN argsCall effCall)⟩,
      ⟨sid17, .define n17 (.const c17)⟩,
      ⟨sid18, .define n18 (.binary (.comp .notEq) opL opR)⟩,
      ⟨sid19, .define n19 (.forward f18)⟩,
      ⟨sid20, .define n20 (.borrow ⟨.capabilityTarget 5, pth20, pty20⟩ .mut prov20)⟩,
      ⟨sid21, .define n21 (.call csFin finishN argsFin effFin)⟩,
      ⟨sidE, .«end» acc20⟩])
    (htm : blk.terminator = .return (some nret))
    (hndN : [0, 1, 2, 3, 4, 5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21].Nodup)
    (hn16 : n16 < b.values.size) (hn17 : n17 < b.values.size) (hn18 : n18 < b.values.size)
    (hn19 : n19 < b.values.size) (hn20 : n20 < b.values.size) (hn21 : n21 < b.values.size)
    (hcallBi : callBuiltinOk P callN = true)
    (hcallArgs : callArgsIs argsCall effCall [2, n6, n7, n8, n10, n12, n15] = true)
    (hc17 : sconstInt? P c17 = some 0)
    (hn16Ty : (b.values[n16]?.map fun vi => Fe.Link2.isIntTy P vi.ty 256 false).getD false = true)
    (hopL : opL.value = n16) (hopR : opR.value = n17) (hf18 : f18.value = n18)
    (hpth20 : pth20 = #[]) (hcallFin : callArgsIs argsFin effFin [n19, n20] = true)
    (hnret : nret.value = n21)
    (hfinBody : (nBodyOf P finishN).isSome = true)
    (hgas : gas < 2 ^ 256) (haddr : addr < 2 ^ 256) (hwei : wei < 2 ^ 256)
    (hnf : NoFlags b) (h10_b : fr10.body = b) (h10_blk : fr10.block = 0) (h10_st : fr10.stmt = 10)
    (h10_w : fr10.work = []) (h10_ss : fr10.sessions = #[]) (h10_br : fr10.borrows = #[])
    (h10_pn : fr10.pending = none) (hsz10 : fr10.env.size = b.values.size)
    (h10_2 : fr10.env[2]? = some (some (.int gas)))
    (h10_5 : fr10.env[5]? = some (some (.ref (.cell bufCid []))))
    (h10_6 : fr10.env[n6]? = some (some (.int addr)))
    (h10_7 : fr10.env[n7]? = some (some (.int wei)))
    (h10_8 : fr10.env[n8]? = some (some (.ptr slAddr)))
    (h10_10 : fr10.env[n10]? = some (some (.int 0)))
    (h10_12 : fr10.env[n12]? = some (some (.ptr bufAddr)))
    (h10_15 : fr10.env[n15]? = some (some (.int 0))) :
    ((((specHost regionLen creations).messageCall .call #[gas, addr, wei, slAddr, 0, bufAddr, 0]).exec I w =
        some (.error .static)) →
      StepExits P (specHost regionLen creations) I ⟨fr10 :: rest⟩ s w .static) ∧
    (∀ z w' outV, (z = 0 ∨ z = 1) →
      ((specHost regionLen creations).messageCall .call #[gas, addr, wei, slAddr, 0, bufAddr, 0]).exec I w =
        some (.ok (some z, w')) →
      (∀ rF, ReturnsTo P (specHost regionLen creations) I finishN
        #[.bool (decide ((z : Int) != 0)), .ref (.cell bufCid [])] #[] rF s w' outV s' w') →
      ∃ frR, Steps P (specHost regionLen creations) I ⟨fr10 :: rest⟩ s w ⟨frR :: rest⟩ s' w' ∧
        AtReturn frR outV) := by
  have hs10 : blk.statements[10]? = some ⟨sid16, .define n16 (.call csCall callN argsCall effCall)⟩ := by
    rw [← Array.getElem?_toList, hstmts]; rfl
  have hcall7 : ∃ o0 o1 o2 o3 o4 o5 o6, argsCall = #[o0, o1, o2, o3, o4, o5, o6] ∧ effCall = #[] ∧
      o0.value = 2 ∧ o1.value = n6 ∧ o2.value = n7 ∧ o3.value = n8 ∧ o4.value = n10 ∧ o5.value = n12 ∧ o6.value = n15 := by
    unfold callArgsIs argVals at hcallArgs
    simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hcallArgs
    cases hL : argsCall.toList with
    | nil => simp [hL] at hcallArgs
    | cons o0 l1 => cases l1 with | nil => simp [hL] at hcallArgs | cons o1 l2 =>
      cases l2 with | nil => simp [hL] at hcallArgs | cons o2 l3 =>
      cases l3 with | nil => simp [hL] at hcallArgs | cons o3 l4 =>
      cases l4 with | nil => simp [hL] at hcallArgs | cons o4 l5 =>
      cases l5 with | nil => simp [hL] at hcallArgs | cons o5 l6 =>
      cases l6 with | nil => simp [hL] at hcallArgs | cons o6 l7 =>
      cases l7 with
      | cons _ _ => simp [hL] at hcallArgs
      | nil =>
        simp [hL] at hcallArgs
        obtain ⟨heff, h0, h1, h2, h3, h4, h5, h6⟩ := hcallArgs
        exact ⟨o0, o1, o2, o3, o4, o5, o6, by rw [← Array.toArray_toList (xs := argsCall), hL],
          heff, h0, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, rfl, rfl, ho0, ho1, ho2, ho3, ho4, ho5, ho6⟩ := hcall7
  have hmapCall : (#[o0, o1, o2, o3, o4, o5, o6] : Array Operand).mapM (fun o => fr10.value o.value) =
      (pure #[.int gas, .int addr, .int wei, .ptr slAddr, .int 0, .ptr bufAddr, .int 0] :
        InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, ho0, ho1, ho2, ho3, ho4, ho5, ho6, h10_2, h10_6, h10_7, h10_8, h10_10, h10_12, h10_15]
  have hat10 : AtStmt fr10 blk ⟨sid16, .define n16 (.call csCall callN #[o0, o1, o2, o3, o4, o5, o6] #[])⟩ :=
    AtStmt.mk (fr := fr10) (h10_b ▸ hnf) (by rw [h10_b, h10_blk]; exact hblk0) (by rw [h10_st]; exact hs10) h10_w
  constructor
  · intro hmcS
    exact step_call_evmCall_exit hat10 hmapCall hcallBi hgas haddr hwei (.inr rfl) (by decide) (.inr rfl) (by decide) hmcS
  · intro z w' outV hz01 hmcOk hretF
    have hzLt : z < 2 ^ 256 := by rcases hz01 with rfl | rfl <;> decide
    have hS10 := step_call_evmCall_ok hat10 hmapCall hcallBi hgas haddr hwei (.inr rfl) (by decide) (.inr rfl) (by decide)
      hmcOk hzLt (by rw [hsz10]; omega) (rest := rest) (s := s) (w := w)
    obtain ⟨vi5, ci5, ck5, inner5, hvi5, hci5, hck5⟩ := hasCapTarget_spec hct5
    simp only [List.nodup_cons, List.mem_cons, not_or] at hndN
    have hs11 : blk.statements[11]? = some ⟨sid17, .define n17 (.const c17)⟩ := by
      rw [← Array.getElem?_toList, hstmts]; rfl
    have hs12 : blk.statements[12]? = some ⟨sid18, .define n18 (.binary (.comp .notEq) opL opR)⟩ := by
      rw [← Array.getElem?_toList, hstmts]; rfl
    have hs13 : blk.statements[13]? = some ⟨sid19, .define n19 (.forward f18)⟩ := by
      rw [← Array.getElem?_toList, hstmts]; rfl
    have hs14 : blk.statements[14]? = some ⟨sid20, .define n20 (.borrow ⟨.capabilityTarget 5, #[], pty20⟩ .mut prov20)⟩ := by
      rw [← Array.getElem?_toList, hstmts, hpth20]; rfl
    have hs15 : blk.statements[15]? = some ⟨sid21, .define n21 (.call csFin finishN argsFin effFin)⟩ := by
      rw [← Array.getElem?_toList, hstmts]; rfl
    have hs16 : blk.statements[16]? = some ⟨sidE, .«end» acc20⟩ := by
      rw [← Array.getElem?_toList, hstmts]; rfl
    have hs17 : blk.statements[17]? = none := by
      rw [← Array.getElem?_toList, hstmts]; rfl
    let succBool : Bool := decide ((z : Int) != 0)
    obtain ⟨fr14, hs10_14, h14_b, h14_blk, h14_st, h14_w, h14_ss, h14_br, h14_pn, hsz14, h14_5, h14_19⟩ :
        ∃ fr14 : Frame,
          Steps P (specHost regionLen creations) I ⟨fr10 :: rest⟩ s w ⟨fr14 :: rest⟩ s w' ∧
          fr14.body = b ∧ fr14.block = 0 ∧ fr14.stmt = 14 ∧ fr14.work = [] ∧
          fr14.sessions = #[] ∧ fr14.borrows = #[] ∧ fr14.pending = none ∧ fr14.env.size = b.values.size ∧
          fr14.env[5]? = some (some (.ref (.cell bufCid []))) ∧
          fr14.env[n19]? = some (some (.bool succBool)) := by
      let fr11 := (fr10.setVal n16 (.int z)).succ
      have hsz11 : fr11.env.size = b.values.size := by simp [fr11, Frame.succ, hsz10]
      have hS11 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
        (AtStmt.mk (fr := fr11) (h10_b ▸ hnf) (by simp [fr11, Frame.succ, h10_b, h10_blk]; exact hblk0) (by simpa [fr11, Frame.succ, h10_st] using hs11) rfl)
        (evalExpr_sconstInt (by decide) (sconstInt?_to_is hc17)) (by rw [hsz11]; omega) (rest := rest) (s := s) (w := w')
      let fr12 := (fr11.setVal n17 (.int 0)).succ
      have hsz12 : fr12.env.size = b.values.size := by simp [fr12, Frame.succ, hsz11]
      cases hvi16 : b.values[n16]? with
      | none => simp [hvi16] at hn16Ty
      | some vi16 =>
        rw [hvi16] at hn16Ty; simp only [Option.map_some, Option.getD_some] at hn16Ty
        have hS12_raw := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I)
          (AtStmt.mk (fr := fr12) (h10_b ▸ hnf) (by simp [fr12, fr11, Frame.succ, h10_b, h10_blk]; exact hblk0) (by simpa [fr12, fr11, Frame.succ, h10_st] using hs12) rfl)
          (by rw [hopL]; dsimp only [fr12, Frame.succ]; rw [setVal_env_ne hndN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1]; exact Fe.Link2.setVal_env_self (by rw [hsz10]; omega))
          (by rw [hopR]; dsimp only [fr12, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz11]; omega))
          (by rw [hopL]; simp [fr12, fr11, Frame.succ, h10_b, hvi16]) hn16Ty
          (by rw [hsz12]; omega) (rest := rest) (s := s) (w := w')
        have hS12 : StepTo P (specHost regionLen creations) I ⟨fr12 :: rest⟩ s w' ⟨(fr12.setVal n18 (.bool succBool)).succ :: rest⟩ s w' := by
          have hbEq : ((z : Int) != (0 : Int)) = succBool := by rcases hz01 with rfl | rfl <;> rfl
          simpa [hbEq] using hS12_raw
        let fr13 := (fr12.setVal n18 (.bool succBool)).succ
        have hsz13 : fr13.env.size = b.values.size := by simp [fr13, Frame.succ, hsz12]
        have hS13 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
          (AtStmt.mk (fr := fr13) (h10_b ▸ hnf) (by simp [fr13, fr12, fr11, Frame.succ, h10_b, h10_blk]; exact hblk0) (by simpa [fr13, fr12, fr11, Frame.succ, h10_st] using hs13) rfl)
          (by rw [hf18]; dsimp only [fr13, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz12]; omega))
          (by rw [hsz13]; omega) (rest := rest) (s := s) (w := w')
        refine ⟨(fr13.setVal n19 (.bool succBool)).succ,
          .step hS10 (.step hS11 (.step hS12 (.single hS13))),
          h10_b, h10_blk, by simp [fr13, fr12, fr11, Frame.succ, h10_st], rfl, h10_ss, h10_br, h10_pn,
          by simp [Frame.succ, hsz13], ?_, ?_⟩
        · dsimp only [fr13, fr12, fr11, Frame.succ]
          rw [setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1,
            setVal_env_ne hndN.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1]; exact h10_5
        · dsimp only [Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz13]; omega)
    have hS14 := steps_borrow_capTarget_mut (P := P) (host := specHost regionLen creations) (I := I)
      (AtStmt.mk (fr := fr14) (h14_b ▸ hnf) (by rw [h14_b, h14_blk]; exact hblk0) (by rw [h14_st]; exact hs14) h14_w)
      (by rw [h14_b]; exact hvi5) hci5 hck5 h14_5 (by rw [hsz14]; omega) (rest := rest) (s := s) (w := w')
    let fr15 := (fr14.setVal n20 (.ref (.cell bufCid []))).succ
    have hsz15 : fr15.env.size = b.values.size := by simp [fr15, Frame.succ, hsz14]
    have hfinArgs2 : ∃ of0 of1, argsFin = #[of0, of1] ∧ effFin = #[] ∧ of0.value = n19 ∧ of1.value = n20 := by
      unfold callArgsIs argVals at hcallFin
      simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at hcallFin
      cases hL : argsFin.toList with
      | nil => simp [hL] at hcallFin
      | cons of0 l1 => cases l1 with | nil => simp [hL] at hcallFin | cons of1 l2 =>
        cases l2 with
        | cons _ _ => simp [hL] at hcallFin
        | nil =>
          simp [hL] at hcallFin
          exact ⟨of0, of1, by rw [← Array.toArray_toList (xs := argsFin), hL], hcallFin.1, hcallFin.2.1, hcallFin.2.2⟩
    obtain ⟨of0, of1, rfl, rfl, hof0, hof1⟩ := hfinArgs2
    have hS15 : Steps P (specHost regionLen creations) I ⟨fr15 :: rest⟩ s w' ⟨(fr15.setVal n21 outV).succ :: rest⟩ s' w' := by
      have hmap : (#[of0, of1] : Array Operand).mapM (fun o => fr15.value o.value) =
          (pure #[.bool succBool, .ref (.cell bufCid [])] : InterpM Fe.EVM.Env World (Array Value)) := by
        have hg0 : fr15.env[of0.value]? = some (some (.bool succBool)) := by
          rw [hof0]; dsimp only [fr15, Frame.succ]
          rw [setVal_env_ne hndN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1]; exact h14_19
        have hg1 : fr15.env[of1.value]? = some (some (.ref (.cell bufCid []))) := by
          rw [hof1]; dsimp only [fr15, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz14]; omega)
        simp [Frame.value, hg0, hg1]
      exact steps_call_body_define
        (AtStmt.mk (fr := fr15) (h14_b ▸ hnf) (by simp [fr15, Frame.succ, h14_b, h14_blk]; exact hblk0) (by simpa [fr15, Frame.succ, h14_st] using hs15) rfl)
        hmap hfinBody (by rw [hsz15]; omega) h14_pn (hretF _)
    let fr16 := (fr15.setVal n21 outV).succ
    have hS16 := Fe.Link2.Events.step_end_empty (P := P) (host := specHost regionLen creations) (I := I)
      (AtStmt.mk (fr := fr16) (h14_b ▸ hnf) (by simp [fr16, fr15, Frame.succ, h14_b, h14_blk]; exact hblk0) (by simpa [fr16, fr15, Frame.succ, h14_st] using hs16) rfl)
      h14_ss h14_br (rest := rest) (s := s') (w := w')
    let fr17 := fr16.succ
    have hret : AtReturn fr17 outV :=
      atReturn_of (h14_b ▸ hnf)
        (by simp [fr17, fr16, fr15, Frame.succ, h14_b, h14_blk]; exact hblk0)
        (by simpa [fr17, fr16, fr15, Frame.succ, h14_st] using hs17) htm rfl h14_ss h14_br
        (by dsimp only [RetVal, fr17, fr16, Frame.succ]; rw [hnret]; exact Fe.Link2.setVal_env_self (by rw [hsz15]; omega))
    exact ⟨fr17, hs10_14.trans (hS14.trans (hS15.trans (.single hS16))), hret⟩

theorem rawCall_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {evmRef : Ref} {addrCid weiCid slCid bufCid slBlk bufBlk addr gas wei slAddr bufAddr : Nat}
    {weiPath : List CellStep} {weiX : Value} {slPtrVal bufPtrVal : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut} {G : W} {s : InterpState} {w : World} {rest : List Frame}
    (hok : rawCallOk P S.module gU gN = true)
    (hrel : StRel G s w st)
    (haddr : addr < 2 ^ 256) (hgas : gas < 2 ^ 256) (hwei : wei < 2 ^ 256)
    (hslObj : ObjBlock st slBlk 64)
    (hslWr0 : (st.cellsAt slBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hslLd0 : st.load slBlk 0 (.int 256) = some slPtrVal) (hslFit0 : slPtrVal.fits (.int 256) = true)
    (hslSc : slPtrVal.isScalar = true)
    (hslWr1 : (st.cellsAt slBlk 32 32).all Fe.Sonatina.H.MByte.written = true)
    (hslLd1 : st.load slBlk 32 (.int 256) = some (.int 256 0))
    (hbfObj : ObjBlock st bufBlk 96)
    (hnoObj : ∀ e ∈ G.objs, e.block ≠ bufBlk)
    (hnoHeap : ∀ e ∈ G.heap, e.block ≠ bufBlk)
    (hnoWr : ∀ b' lo hi, (b', lo, hi) ∈ G.written → b' ≠ bufBlk)
    (hbfWr0 : (st.cellsAt bufBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hbfLd0 : st.load bufBlk 0 (.int 256) = some bufPtrVal) (hbfSc : bufPtrVal.isScalar = true)
    (hbfWr2 : (st.cellsAt bufBlk 64 32).all Fe.Sonatina.H.MByte.written = true)
    (hbfLd2 : st.load bufBlk 64 (.int 256) = some (.int 256 0))
    (haddrCell : s.cells[addrCid]? = some (some (.agg #[.int addr])))
    (hweiCell : s.cells[weiCid]? = some (some weiX)) (hweiGet : weiX.get weiPath = .ok (.agg #[.int wei]))
    (hslCell : s.cells[slCid]? = some (some (.agg #[.ptr slAddr, .int 0])))
    (hbfCell : s.cells[bufCid]? = some (some (.agg #[.ptr bufAddr, .int 0, .int 0])))
    (hrun : ExecFunc S I gU [.agg [.int 256 addr], .int 256 gas, .agg [.int 256 wei], .ptr slBlk 0, .ptr bufBlk 0] st o) :
    let nArgs : Array Value := #[.ref evmRef, .ref (.cell addrCid []), .int gas, .ref (.cell weiCid weiPath), .ref (.cell slCid []), .ref (.cell bufCid [])]
    (o = .halt (.ends (.error .static)) ∧
      ExitsWith P (specHost regionLen creations) I gN nArgs #[] rest s w .static) ∨
    (∃ (z : Nat) (w' : World) (st' : Fe.Sonatina.H.State),
      (z = 0 ∨ z = 1) ∧
      (let succBool := decide ((z : Int) != 0)
       let rds := (UInt256.ofNat w'.returnData.size).toNat
       let s' := { s with cells := s.cells.set bufCid (some (.agg #[.ptr bufAddr, .int 0, .int 0])) (Array.getElem?_eq_some_iff.mp hbfCell).1 }
       o = .ret [.agg [.int 1 z, .int 256 rds]] st' ∧
       ReturnsTo P (specHost regionLen creations) I gN nArgs #[] rest s w
         (.agg #[.bool succBool, .int rds]) s' w' ∧
       StRel G s w' st')) := by
  intro nArgs
  unfold rawCallOk at hok
  split at hok; swap; · cases hok
  rename_i a0 addrS a1 a2 weiS a3 sliceS a4 bufS b1 b hu hbN
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hbody⟩ := hok
  split at hbody; swap; · cases hbody
  rename_i v7 ea0 v9 asWeiU ca2 v11 slicePtrU ca3p v12 sliceLenU ca3l v14 bufPtrU ca4p v15 capU ca4c
    v17 cg ca cv cap cal crp crl v18 cv17 v19 cv18 v20 outS finishU cf19 cfa4 rv20 hb1B hb1T
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbody
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hndU⟩, hea0⟩, hca2⟩, hca3p⟩, hca3l⟩, hca4p⟩, hca4c⟩,
    hcg⟩, hca⟩, hcv⟩, hcapA⟩, hcal⟩, hcrp⟩, hcrl⟩, hcv17⟩, hcv18⟩, hcf19⟩, hcfa4⟩, hrv20⟩,
    hInN⟩, hcf1⟩, hct5⟩, _⟩, hblksN⟩ := hbody
  subst ea0 ca2 ca3p ca3l ca4p ca4c cg ca cv cap cal crp crl cv17 cv18 cf19 cfa4 rv20
  cases hblk0 : b.blocks[0]? with
  | none => simp [hblk0] at hblksN
  | some blk =>
    rw [hblk0] at hblksN; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblksN
    obtain ⟨_, hstsN⟩ := hblksN
    split at hstsN; swap; · cases hstsN
    rename_i sid6 n6 pth6 pty6 rm6 sid7 n7 csW asWeiN argsW effW sid8 n8 csSP slicePtrN argsSP effSP
      sid9 n9 csSL sliceLenN argsSL effSL sid10 n10 sc9 scTy10 sid11 n11 pth11 pty11
      sid12 n12 csBP bufPtrN argsBP effBP sid13 n13 pth13 pty13 sid14 n14 csCap capN argsCap effCap
      sid15 n15 sc14 scTy15 sid16 n16 csCall callN argsCall effCall sid17 n17 c17
      sid18 n18 opL opR sid19 n19 f18 sid20 n20 pth20 pty20 prov20 sid21 n21 csFin finishN argsFin effFin
      sidE acc20 nret hstmts htm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff] at hstsN
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hndN, hn6⟩, hn7⟩, hn8⟩, hn9⟩, hn10⟩, hn11⟩, hn12⟩, hn13⟩,
      hn14⟩, hn15⟩, hn16⟩, hn17⟩, hn18⟩, hn19⟩, hn20⟩, hn21⟩, hpth6⟩, hcallW⟩, hcallSP⟩, hcallSL⟩,
      hsc9⟩, hn9Ty⟩, hscTy10⟩, hpth11⟩, hcallBP⟩, hpth13⟩, hcallCap⟩, hsc14⟩, hn14Ty⟩, hscTy15⟩,
      hcallBi⟩, hcallArgs⟩, hc17⟩, hn16Ty⟩, hopL⟩, hopR⟩, hf18⟩, hpth20⟩, hcallFin⟩, _⟩, hnret⟩,
      hasWeiOk⟩, hslPtrOk⟩, hslLenOk⟩, hbfPtrOk⟩, hcapOk⟩, hfinOk⟩ := hstsN
    obtain ⟨hasWeiRet, hUCase⟩ := rawCallU_sound (regionLen := regionLen) (creations := creations)
      (slAddr := slAddr) hu hb1B hb1T hndU hasWeiOk hslPtrOk hslLenOk hbfPtrOk hcapOk hfinOk
      hrel hwei hslObj hslWr0 hslLd0 hslFit0 hslSc hslWr1 hslLd1 hbfObj hnoObj hnoHeap hnoWr
      hbfWr0 hbfLd0 hbfSc hbfWr2 hbfLd2 hweiCell hweiGet hbfCell hrun
    have hasWeiBody : (nBodyOf P asWeiN).isSome = true := by
      unfold asWeiOk bodyOf at hasWeiOk
      cases huW : uSingleBlock? S.module asWeiU <;> cases hbW : nBodyOf P asWeiN <;> simp [huW, hbW] at hasWeiOk; rfl
    have hslPtrBody : (nBodyOf P slicePtrN).isSome = true := by
      have h2 := (Bool.and_eq_true _ _ |>.mp hslPtrOk).2; unfold sliceFieldLoadNOk at h2
      cases hb' : nBodyOf P slicePtrN <;> simp [hb'] at h2; rfl
    have hslLenBody : (nBodyOf P sliceLenN).isSome = true := by
      have h2 := (Bool.and_eq_true _ _ |>.mp hslLenOk).2; unfold sliceFieldLoadNOk at h2
      cases hb' : nBodyOf P sliceLenN <;> simp [hb'] at h2; rfl
    have hbfPtrBody : (nBodyOf P bufPtrN).isSome = true := by
      have h2 := (Bool.and_eq_true _ _ |>.mp hbfPtrOk).2; unfold sliceFieldLoadNOk at h2
      cases hb' : nBodyOf P bufPtrN <;> simp [hb'] at h2; rfl
    have hcapBody : (nBodyOf P capN).isSome = true := by
      have h2 := (Bool.and_eq_true _ _ |>.mp hcapOk).2; unfold sliceFieldLoadNOk at h2
      cases hb' : nBodyOf P capN <;> simp [hb'] at h2; rfl
    have hfinBody : (nBodyOf P finishN).isSome = true := by
      cases hbF : nBodyOf P finishN with
      | none => simp [finishRawCallOk, bodyOf, hbF] at hfinOk
      | some _ => rfl
    obtain ⟨fr0, fr10, hent, hs0_10, hnf, h10_b, h10_blk, h10_st, h10_w, h10_ss, h10_br, h10_pn, hsz10,
      h10_2, h10_5, h10_6, h10_7, h10_8, h10_10, h10_12, h10_15⟩ :=
      rawCallN_prefix (regionLen := regionLen) (creations := creations) (I := I) (rest := rest)
        hbN hInN hcf1 hct5 hblk0 hstmts hndN hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15
        hpth6 hcallW hcallSP hcallSL hsc9 hn9Ty hscTy10 hpth11 hcallBP hpth13 hcallCap hsc14 hn14Ty hscTy15
        haddrCell hasWeiBody hasWeiRet
        hslPtrBody (sliceFieldLoadN_sound (Bool.and_eq_true _ _ |>.mp hslPtrOk).2 hslCell rfl)
        hslLenBody (sliceFieldLoadN_sound (Bool.and_eq_true _ _ |>.mp hslLenOk).2 hslCell rfl)
        hbfPtrBody (sliceFieldLoadN_sound (Bool.and_eq_true _ _ |>.mp hbfPtrOk).2 hbfCell rfl)
        hcapBody (sliceFieldLoadN_sound (Bool.and_eq_true _ _ |>.mp hcapOk).2 hbfCell rfl)
    let s' : InterpState := { s with cells := s.cells.set bufCid (some (.agg #[.ptr bufAddr, .int 0, .int 0])) (Array.getElem?_eq_some_iff.mp hbfCell).1 }
    obtain ⟨hSufExit, hSufOk⟩ := rawCallN_suffix (regionLen := regionLen) (creations := creations) (I := I)
      (s' := s') (rest := rest) hct5 hblk0 hstmts htm hndN hn16 hn17 hn18 hn19 hn20 hn21
      hcallBi hcallArgs hc17 hn16Ty hopL hopR hf18 hpth20 hcallFin hnret hfinBody hgas haddr hwei
      hnf h10_b h10_blk h10_st h10_w h10_ss h10_br h10_pn hsz10 h10_2 h10_5 h10_6 h10_7 h10_8 h10_10 h10_12 h10_15
    rcases hUCase with ⟨hoHalt, hmcS⟩ | ⟨z, w', st', hz01, hmcOk, hoRet, hretF, hrel'⟩
    · exact .inl ⟨hoHalt, .inr ⟨fr0, s, w, ⟨fr10 :: rest⟩, s, w, hent, hs0_10, hSufExit hmcS⟩⟩
    · obtain ⟨frR, hs10_R, hretR⟩ := hSufOk z w' _ hz01 hmcOk hretF
      exact .inr ⟨z, w', st', hz01, hoRet, ⟨fr0, s, w, frR, hent, hs0_10.trans hs10_R, hretR⟩, hrel'⟩

/-- Soundness of `memBufferDropZeroNOk` (`MemBuffer::drop` when `cap = 0`): takes `bb0 -> bb2 -> bb3` without dealloc. -/
theorem memBufferDropZeroN_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {mbTy : TypeId} {addr len : Nat}
    {s : InterpState} {w : World}
    (hnOk : memBufferDropZeroNOk P gN mbTy = true) :
    ∀ rest,
      ReturnsTo P (specHost regionLen creations) I gN #[.agg #[.ptr addr, .int len, .int 0]] #[] rest s w unitValue s w := by
  intro rest
  unfold memBufferDropZeroNOk at hnOk
  cases hfn : P.funcs[gN]? with
  | none => simp [hfn] at hnOk
  | some fn =>
    rw [hfn] at hnOk; dsimp only at hnOk
    cases hfk : fn.kind with
    | intrinsic _ _ _ _ => rw [hfk] at hnOk; cases hnOk
    | body owner proj dropImpl resTy b =>
      rw [hfk] at hnOk
      cases dropImpl with
      | false => cases hnOk
      | true =>
        simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq] at hnOk
        obtain ⟨⟨⟨⟨⟨⟨⟨hent0, hpc⟩, hrtE⟩, hinSz⟩, hv0lt⟩, hdrops⟩, hin0⟩, hblks⟩ := hnOk
        cases hd : b.drops with
        | none => rw [hd] at hdrops; cases hdrops
        | some d =>
          rw [hd] at hdrops; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hdrops
          obtain ⟨hdFl, hdUp⟩ := hdrops
          have hnf : NoFlags b := by unfold NoFlags; simp [hd, hdUp]
          cases hi0 : b.inputs[0]? with
          | none => rw [hi0] at hin0; cases hin0
          | some inp =>
          rw [hi0] at hin0
          cases hv0i : b.values[0]? with
          | none => rw [hv0i] at hin0; cases hin0
          | some vi0 =>
          rw [hv0i] at hin0; dsimp only at hin0
          simp only [Bool.and_eq_true, beq_iff_eq] at hin0
          obtain ⟨⟨⟨⟨hinP, hinT⟩, hvi0Ty⟩, hvi0Def⟩, hmbInfo⟩ := hin0
          cases hti : P.types[mbTy]? with
          | none => rw [hti] at hmbInfo; cases hmbInfo
          | some ti =>
          rw [hti] at hmbInfo; dsimp only at hmbInfo
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmbInfo
          obtain ⟨hncap, hftsM⟩ := hmbInfo
          cases hfts : Fe.Sem.fieldTys ti with
          | none => rw [hfts] at hftsM; cases hftsM
          | some fts =>
          rw [hfts] at hftsM
          cases h0 : b.blocks[0]? with
          | none => rw [h0] at hblks; cases hblks
          | some blk0 =>
          rw [h0] at hblks
          cases h2 : b.blocks[2]? with
          | none => rw [h2] at hblks; cases hblks
          | some blk2 =>
          rw [h2] at hblks
          cases h3 : b.blocks[3]? with
          | none => rw [h3] at hblks; cases hblks
          | some blk3 =>
          rw [h3] at hblks; dsimp only at hblks
          simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
          obtain ⟨⟨⟨hp0, hp2⟩, hp3⟩, hst⟩ := hblks
          split at hst; swap; · cases hst
          rename_i sid1 v1 op0 pth2 sid2 v2 c0 sid3 v3 op1 op2 op3 tThen a0e
            sid7 v7 cUnit sid8 v8 op7 a2g sidD vd hs0 ht0 hs2 ht2 hs3 ht3
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Array.isEmpty_iff, beq_iff_eq] at hst
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1, hv2⟩, hv3⟩, hv7⟩, hv8⟩,
            hv10⟩, hv20⟩, hv30⟩, hv21⟩, hv70⟩, hv80⟩, ha0e⟩, ha2g⟩,
            hop0⟩, hop1⟩, hop2⟩, hop3⟩, hop7⟩, hvd⟩, hpth2⟩, hc0⟩, hcUnit⟩, hty1⟩, hdrOk⟩ := hst
          subst hvd
          have hpth2Eq : pth2 = #[.field 2] := by
            have := congrArg List.toArray (list_beq_field_singleton hpth2)
            simpa [Array.toArray_toList] using this
          have hcUnitEq : cUnit = .value .unit := by
            cases cUnit with
            | value cv => cases cv <;> simp at hcUnit; rfl
            | _ => simp at hcUnit
          subst hcUnitEq
          let mbVal : Value := .agg #[.ptr addr, .int len, .int 0]
          let frInit := frame0 gN b #[] s.cells.size
          let fr0 := frInit.setVal 0 mbVal
          have hent : EnterOk P (specHost regionLen creations) I gN #[mbVal] #[] s w fr0 s w := by
            unfold EnterOk
            have hbiEq : b.inputs = #[inp] := by
              have h1l : b.inputs.toList.length = 1 := by simpa using hinSz
              cases hL : b.inputs.toList with
              | nil => simp [hL] at h1l
              | cons x xs =>
                cases xs with
                | cons _ _ => simp [hL] at h1l
                | nil =>
                  have hx : x = inp := by
                    have := hi0; rw [← Array.getElem?_toList, hL] at this; exact Option.some.inj this
                  subst hx; have := congrArg List.toArray hL; simpa using this
            have hfrInit : (Frame.mk gN b b.entry 0 (Array.replicate b.values.size none) #[] #[] none #[] [] ((b.drops.map (·.flags)).getD #[])) = frInit := by
              simp [frInit, frame0, rootsFrom, hrtE]
            have hfl := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) (fr := frInit) hnf (.blockStart b.entry)
            have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
              simp [Frame.valueTy, frInit, frame0, hv0i, expectSome_some]
            have hmat : (materialize P vi0.ty (.agg #[.ptr addr, .int len, .int 0]) : InterpM Fe.EVM.Env World Value) = pure mbVal := by
              rw [hvi0Ty]; simp only [materialize, typeInfo, hti, expectSome_some, pure_bind]
              cases htk : ti.kind <;> simp [capTy, hti, htk, mbVal] at hncap ⊢
            have hdef0 : 0 < frInit.env.size := by simp [frInit, frame0, hv0lt]
            have hinpK : ∃ sc, inp.input = .param 0 sc false := by
              cases hk : inp.input with
              | param idx sc sp =>
                cases idx with
                | zero => cases sp with | false => exact ⟨sc, rfl⟩ | true => simp [hk] at hinP
                | succ _ => simp [hk] at hinP
              | _ => simp [hk] at hinP
            obtain ⟨sc0, hinpEq⟩ := hinpK
            have hinTEq : inp.target = .value 0 := by
              cases htg : inp.target with
              | value v =>
                rw [htg] at hinT
                have hv0 : v = 0 := by simpa [BEq.beq, instBEqInputTarget.beq] using hinT
                rw [hv0]
              | root _ => simp [htg, BEq.beq, instBEqInputTarget.beq] at hinT
            simp only [enter, hfn, hfk, expectSome_some, pure_bind, hpc, List.size_toArray,
              List.length_cons, List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              hrtE, Array.mapM_empty, hfrInit, hfl, hbiEq, ← Array.foldlM_toList,
              List.foldlM_cons, List.foldlM_nil, hinpEq, Array.getElem?_singleton, hinTEq,
              mbVal, hvt0, hmat, define_eq hdef0, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
            rfl
          -- Opaque Phase 1: bb0 -> bb2
          obtain ⟨fr2, hbb0, h2_fn, h2_b, h2_blk, h2_st, h2_w, h2_ss, h2_br, h2_sz, h2_0⟩ :
              ∃ fr2 : Frame,
                Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr2 :: rest⟩ s w ∧
                fr2.func = gN ∧ fr2.body = b ∧ fr2.block = 2 ∧ fr2.stmt = 0 ∧ fr2.work = [] ∧
                fr2.sessions = #[] ∧ fr2.borrows = #[] ∧ fr2.env.size = b.values.size ∧
                fr2.env[0]? = some (some mbVal) := by
            have h0_0 : blk0.statements[0]? = some ⟨sid1, .define v1 (.projectValue op0 #[.field 2])⟩ := by
              rw [← hpth2Eq]; simp [← Array.getElem?_toList, hs0]
            have h0_1 : blk0.statements[1]? = some ⟨sid2, .define v2 (.const c0)⟩ := by simp [← Array.getElem?_toList, hs0]
            have h0_2 : blk0.statements[2]? = some ⟨sid3, .define v3 (.binary (.comp .notEq) op1 op2)⟩ := by simp [← Array.getElem?_toList, hs0]
            have h0_3 : blk0.statements[3]? = none := by simp [← Array.getElem?_toList, hs0]
            let fr0_1 := (fr0.setVal v1 (.int 0)).succ
            let fr0_2 := (fr0_1.setVal v2 (.int 0)).succ
            let fr0_3 := (fr0_2.setVal v3 (.bool false)).succ
            have hs0_0 := step_define_projField (P := P) (host := specHost regionLen creations) (I := I)
              (blk := blk0) (sid := sid1) (v := v1) (op := op0) (idx := 2) (fields := #[.ptr addr, .int len, .int 0]) (fv := .int 0)
              (AtStmt.mk (fr := fr0) hnf (by simp [fr0, frInit, frame0, Frame.setVal, hent0, h0]) h0_0 rfl)
              (by rw [hop0]; exact Fe.Link2.setVal_env_self (by simp [frInit, frame0, hv0lt]))
              rfl (by simp [fr0, frInit, frame0, Frame.setVal, hv1]) (rest := rest) (s := s) (w := w)
            have hs0_1 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
              (blk := blk0) (sid := sid2) (v := v2) (c := c0)
              (AtStmt.mk (fr := fr0_1) hnf (by simp [fr0_1, fr0, frInit, frame0, Frame.succ, Frame.setVal, hent0, h0])
                (by simpa [fr0_1, fr0, frInit, frame0, Frame.succ, Frame.setVal] using h0_1) rfl)
              (evalExpr_sconstInt (by decide) (sconstInt?_to_is hc0))
              (by simp [fr0_1, fr0, frInit, frame0, Frame.succ, Frame.setVal, hv2]) (rest := rest) (s := s) (w := w)
            cases hvi1 : b.values[v1]? with
            | none => simp [hvi1] at hty1
            | some vi1 =>
              rw [hvi1] at hty1
              have hs0_2 := step_define_cmp (P := P) (host := specHost regionLen creations) (I := I)
                (blk := blk0) (sid := sid3) (v := v3) (cop := .notEq) (lhs := op1) (rhs := op2)
                (AtStmt.mk (fr := fr0_2) hnf (by simp [fr0_2, fr0_1, fr0, frInit, frame0, Frame.succ, Frame.setVal, hent0, h0])
                  (by simpa [fr0_2, fr0_1, fr0, frInit, frame0, Frame.succ, Frame.setVal] using h0_2) rfl)
                (by rw [hop1]; dsimp only [fr0_2, fr0_1, Frame.succ]; rw [setVal_env_ne (Ne.symm hv21)]; exact Fe.Link2.setVal_env_self (by simp [fr0, frInit, frame0, hv1]))
                (by rw [hop2]; dsimp only [fr0_2, Frame.succ]; exact Fe.Link2.setVal_env_self (by simp [fr0_1, fr0, frInit, frame0, Frame.succ, hv2]))
                (by rw [hop1]; simp [fr0_2, fr0_1, fr0, frInit, frame0, Frame.succ, Frame.setVal, hvi1]) hty1
                (by simp [fr0_2, fr0_1, fr0, frInit, frame0, Frame.succ, Frame.setVal, hv3]) (rest := rest) (s := s) (w := w)
              have hbr := step_term_branch0 (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr0_3) hnf (by simp [fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, Frame.succ, hent0, h0])
                (by simp [fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, Frame.succ, h0_3]) rfl ht0
                (by rw [hop3]; dsimp only [fr0_3, Frame.succ]; exact Fe.Link2.setVal_env_self (by simp [fr0_2, fr0_1, fr0, frInit, frame0, Frame.succ, hv3]))
                (by simp [ha0e]) (by simp [fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, Frame.succ, h2]) hp2
                (rest := rest) (s := s) (w := w)
              refine ⟨fr0_3.goto 2, .step hs0_0 (.step hs0_1 (.step hs0_2 (.single hbr))),
                rfl, rfl, rfl, rfl, rfl,
                by simp [fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, Frame.succ, Frame.goto],
                by simp [fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, Frame.succ, Frame.goto],
                by simp [fr0_3, fr0_2, fr0_1, fr0, frInit, frame0, Frame.succ, Frame.goto], ?_⟩
              dsimp only [fr0_3, fr0_2, fr0_1, Frame.succ, Frame.goto]
              rw [setVal_env_ne (Ne.symm hv30), setVal_env_ne (Ne.symm hv20), setVal_env_ne (Ne.symm hv10)]
              exact Fe.Link2.setVal_env_self (by simp [frInit, frame0, hv0lt])
          -- Opaque Phase 2: bb2 -> bb3
          obtain ⟨fr3, hbb2, h3_fn, h3_b, h3_blk, h3_st, h3_w, h3_ss, h3_br, h3_0⟩ :
              ∃ fr3 : Frame,
                Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s w ⟨fr3 :: rest⟩ s w ∧
                fr3.func = gN ∧ fr3.body = b ∧ fr3.block = 3 ∧ fr3.stmt = 0 ∧ fr3.work = [] ∧
                fr3.sessions = #[] ∧ fr3.borrows = #[] ∧ fr3.env[0]? = some (some mbVal) := by
            have h2_0s : blk2.statements[0]? = some ⟨sid7, .define v7 (.const (.value .unit))⟩ := by simp [← Array.getElem?_toList, hs2]
            have h2_1s : blk2.statements[1]? = some ⟨sid8, .define v8 (.forward op7)⟩ := by simp [← Array.getElem?_toList, hs2]
            have h2_2s : blk2.statements[2]? = none := by simp [← Array.getElem?_toList, hs2]
            have hs2_0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
              (AtStmt.mk (fr := fr2) (h2_b ▸ hnf) (by rw [h2_b, h2_blk]; exact h2) (by rw [h2_st]; exact h2_0s) h2_w)
              (val := unitValue) (by unfold evalExpr; rfl) (by rw [h2_sz]; exact hv7) (rest := rest) (s := s) (w := w)
            let fr2_1 := (fr2.setVal v7 unitValue).succ
            have hsz2_1 : fr2_1.env.size = b.values.size := by simp [fr2_1, Frame.succ, h2_sz]
            have hs2_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
              (AtStmt.mk (fr := fr2_1) (h2_b ▸ hnf) (by simp [fr2_1, Frame.succ, h2_b, h2_blk]; exact h2) (by simpa [fr2_1, Frame.succ, h2_st] using h2_1s) rfl)
              (by rw [hop7]; dsimp only [fr2_1, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [h2_sz]; exact hv7))
              (by rw [hsz2_1]; exact hv8) (rest := rest) (s := s) (w := w)
            let fr2_2 := (fr2_1.setVal v8 unitValue).succ
            have hgt := step_term_goto0 (P := P) (host := specHost regionLen creations) (I := I)
              (fr := fr2_2) (h2_b ▸ hnf)
              (by simp [fr2_2, fr2_1, Frame.succ, h2_b, h2_blk]; exact h2)
              (by simp [fr2_2, fr2_1, Frame.succ, h2_st, h2_2s]) rfl (ha2g ▸ ht2)
              (by simp [fr2_2, fr2_1, Frame.succ, h2_b]; exact h3) hp3
              (rest := rest) (s := s) (w := w)
            refine ⟨fr2_2.goto 3, .step hs2_0 (.step hs2_1 (.single hgt)),
              h2_fn, h2_b, rfl, rfl, rfl, h2_ss, h2_br, ?_⟩
            dsimp only [fr2_2, fr2_1, Frame.succ, Frame.goto]
            rw [setVal_env_ne (Ne.symm hv80), setVal_env_ne (Ne.symm hv70)]; exact h2_0
          -- Phase 3: bb3: drop (.value 0) (fieldWise = true, all fields have dropGlue = false) + return none
          have h3_0s : blk3.statements[0]? = some ⟨sidD, .drop (.value 0)⟩ := by simp [← Array.getElem?_toList, hs3]
          have h3_1s : blk3.statements[1]? = none := by simp [← Array.getElem?_toList, hs3]
          unfold dropSingleOk at hdrOk
          rw [hd] at hdrOk; dsimp only at hdrOk
          cases hdr : d.drops.find? (·.statement == sidD) with
          | none => simp [hdr] at hdrOk
          | some dr =>
            rw [hdr] at hdrOk; dsimp only at hdrOk
            cases hpts : dr.parts.toList with
            | nil => simp [hpts] at hdrOk
            | cons pt restP =>
              cases restP with
              | cons _ _ => simp [hpts] at hdrOk
              | nil =>
                simp only [hpts, Bool.and_eq_true, Array.isEmpty_iff] at hdrOk
                obtain ⟨hptFl, hptPth⟩ := hdrOk
                have hblk3 : fr3.body.blocks[fr3.block]? = some blk3 := by rw [h3_b, h3_blk]; exact h3
                have hst3 : blk3.statements[fr3.stmt]? = some ⟨sidD, .drop (.value 0)⟩ := by rw [h3_st]; exact h3_0s
                have hsd1 : StepTo P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w
                    ⟨{ fr3 with work := [.dropParts (.value mbVal) mbTy [pt] true, .finish] } :: rest⟩ s w := by
                  unfold StepTo
                  rw [step_atStmt P (specHost regionLen creations) (AtStmt.mk (fr := fr3) (h3_b ▸ hnf) hblk3 hst3 h3_w)]
                  simp only [execStatement, statementWork, h3_b, h3_fn,
                    hd, hdr, hv0i, hvi0Ty, h3_0, hpts,
                    Frame.valueTy, Frame.value, expectSome_some, pure_bind, map_pure,
                    Option.map_some,
                    StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                  have hvi0Def' : (some vi0.definition == some (ValueDef.entryParam 0)) = true := hvi0Def
                  rw [hvi0Def', hfn]; cases fn; simp only at hfk; subst hfk; rfl
                have hflAll : (pt.flags.allM (fun flag => expectSome s!"no drop flag {flag}" fr3.flags[flag]?) :
                    InterpM Fe.EVM.Env World Bool) = pure true := by rw [hptFl]; simp
                have hsd2 : StepTo P (specHost regionLen creations) I
                    ⟨{ fr3 with work := [.dropParts (.value mbVal) mbTy [pt] true, .finish] } :: rest⟩ s w
                    ⟨{ fr3 with work := [.dropPart ⟨.value mbVal, [], mbTy, [], true⟩, .dropParts (.value mbVal) mbTy [] true, .finish] } :: rest⟩ s w := by
                  unfold StepTo
                  simp only [Sem.step, hblk3, expectSome_some, pure_bind, stepWork, hflAll, hptPth,
                    partTy, Array.toList_empty, List.map_nil, List.length_nil, List.range_zero,
                    List.zip_nil_left, List.filterMapM_nil,
                    StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
                  rfl
                have hsd3 : StepTo P (specHost regionLen creations) I
                    ⟨{ fr3 with work := [.dropPart ⟨.value mbVal, [], mbTy, [], true⟩, .dropParts (.value mbVal) mbTy [] true, .finish] } :: rest⟩ s w
                    ⟨{ fr3 with work := [.destroy (.value mbVal) [] mbTy true, .dropParts (.value mbVal) mbTy [] true, .finish] } :: rest⟩ s w := by
                  unfold StepTo
                  simp only [Sem.step, hblk3, expectSome_some, pure_bind, stepWork,
                    StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
                  rfl
                have hnotEnum : ∀ vs, ti.kind ≠ .enum vs := by
                  intro vs heq; simp [Fe.Sem.fieldTys, heq] at hfts
                have hnotArr : ∀ elem len', ti.kind ≠ .array elem len' := by
                  intro elem len' heq; simp [Fe.Sem.fieldTys, heq] at hfts
                have hsd4 : StepTo P (specHost regionLen creations) I
                    ⟨{ fr3 with work := [.destroy (.value mbVal) [] mbTy true, .dropParts (.value mbVal) mbTy [] true, .finish] } :: rest⟩ s w
                    ⟨{ fr3 with work := ((List.range fts.size).zip fts.toList).map (fun p =>
                        Item.destroy (.value mbVal) ([.field p.1]) p.2 false) ++ [.dropParts (.value mbVal) mbTy [] true, .finish] } :: rest⟩ s w := by
                  unfold StepTo
                  simp only [Sem.step, hblk3, expectSome_some, pure_bind, stepWork, Fold.typeInfo_eq hti,
                    Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                    List.nil_append, StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
                  cases ti.dropImpl <;> cases htk : ti.kind with
                  | enum vs => exact absurd htk (hnotEnum vs)
                  | array elem len' => exact absurd htk (hnotArr elem len')
                  | _ => simp [hfts]; rfl
                have hng : ∀ p ∈ (List.range fts.size).zip fts.toList,
                    ∃ fti, P.types[p.2]? = some fti ∧ fti.dropGlue = false := by
                  intro p hp
                  have hmem : p.2 ∈ fts.toList := (List.of_mem_zip hp).2
                  have hall := Array.all_eq_true.mp hftsM
                  rw [List.mem_iff_getElem] at hmem
                  obtain ⟨i, hi, hp2⟩ := hmem
                  have hi' : i < fts.size := by simpa using hi
                  have hfi := hall i hi'
                  cases hfti : P.types[fts[i]]? with
                  | none => simp [hfti] at hfi
                  | some fti =>
                    rw [hfti] at hfi; simp only [Bool.not_eq_true'] at hfi
                    exact ⟨fti, by rw [← hp2]; simpa using hfti, hfi⟩
                have hdestF : ∀ (xs : List (Nat × TypeId)) (items : List Item),
                    (∀ p ∈ xs, ∃ fti, P.types[p.2]? = some fti ∧ fti.dropGlue = false) →
                    Steps P (specHost regionLen creations) I
                      ⟨{ fr3 with work := xs.map (fun p => Item.destroy (.value mbVal) [.field p.1] p.2 false) ++ items } :: rest⟩ s w
                      ⟨{ fr3 with work := items } :: rest⟩ s w := by
                  intro xs items
                  induction xs with
                  | nil => intro _; exact .refl _ _ _
                  | cons x tl ih =>
                    intro hx
                    obtain ⟨fti, hfti, hgl⟩ := hx x List.mem_cons_self
                    have hstep : StepTo P (specHost regionLen creations) I
                        ⟨{ fr3 with work := Item.destroy (.value mbVal) [.field x.1] x.2 false ::
                            (tl.map (fun p => Item.destroy (.value mbVal) [.field p.1] p.2 false) ++ items) } :: rest⟩ s w
                        ⟨{ fr3 with work := tl.map (fun p => Item.destroy (.value mbVal) [.field p.1] p.2 false) ++ items } :: rest⟩ s w := by
                      unfold StepTo
                      simp only [Sem.step, hblk3, expectSome_some, pure_bind, stepWork, Fold.typeInfo_eq hfti,
                        hgl, Bool.not_false, Bool.and_self, ↓reduceIte, List.nil_append,
                        StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
                      rfl
                    exact .step hstep (ih fun q hq => hx q (List.mem_cons_of_mem _ hq))
                have hsd5 := hdestF _ [.dropParts (.value mbVal) mbTy [] true, .finish] hng
                have hsd6 : StepTo P (specHost regionLen creations) I
                    ⟨{ fr3 with work := [.dropParts (.value mbVal) mbTy [] true, .finish] } :: rest⟩ s w
                    ⟨{ fr3 with work := [.finish] } :: rest⟩ s w := by
                  unfold StepTo
                  simp only [Sem.step, hblk3, expectSome_some, pure_bind, stepWork,
                    StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
                  rfl
                have hsd7 : StepTo P (specHost regionLen creations) I
                    ⟨{ fr3 with work := [.finish] } :: rest⟩ s w ⟨fr3.succ :: rest⟩ s w :=
                  stepTo_finish P (specHost regionLen creations) I (fr := { fr3 with work := [.finish] }) (h3_b ▸ hnf) hblk3 hst3 rfl
                have hret : AtReturn fr3.succ unitValue :=
                  atReturn_of (h3_b ▸ hnf) (by simpa [Frame.succ] using hblk3) (by simp [Frame.succ, h3_st, h3_1s]) ht3 rfl h3_ss h3_br rfl
                exact ⟨fr0, s, w, fr3.succ, hent,
                  hbb0.trans (hbb2.trans (.step hsd1 (.step hsd2 (.step hsd3 (.step hsd4
                    (hsd5.trans (.step hsd6 (.single hsd7)))))))),
                  hret⟩

/-! ## 4. `Call::send_value<Evm>` (`sendValue_sound`) -/

private theorem load_ptr0_of_cells {st : Fe.Sonatina.H.State} {objBlk off b : Nat}
    (h : st.cellsAt objBlk off 32 = (Fe.Sonatina.H.Val.ptr b 0).cells) :
    st.load objBlk off (.int 256) = some (.ptr b 0) := by
  unfold Fe.Sonatina.H.State.load; dsimp only; rw [h]
  rw [Fe.Sonatina.H.cells_val st (.ptr b 0) rfl]
  have hfrags : Fe.Sonatina.H.fragsOf (Fe.Sonatina.H.Val.ptr b 0).cells = some (b, 0) := by
    simp [Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.fragsOf, List.finRange_succ]
  rw [hfrags]; simp

private theorem load_zero_of_cells {st : Fe.Sonatina.H.State} {objBlk off : Nat}
    (h : st.cellsAt objBlk off 32 = (Fe.Sonatina.H.Val.int 256 0).cells) :
    st.load objBlk off (.int 256) = some (.int 256 0) := by
  unfold Fe.Sonatina.H.State.load; dsimp only; rw [h]
  have hmap : (Fe.Sonatina.H.Val.int 256 0).cells.mapM (fun c : MByte => c.val? st.addrOf) =
      some (Fe.Sonatina.H.wordBytes 0).toList := by
    simpa [Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] using
      Fe.Sonatina.H.cells_val st (.int 256 0) rfl
  rw [hmap]
  have hfrags : Fe.Sonatina.H.fragsOf (Fe.Sonatina.H.Val.int 256 0).cells = none := by
    have hlen : (Fe.Sonatina.H.Val.int 256 0).cells.length = 32 := Fe.Sonatina.H.cells_length (.int 256 0) rfl
    have hne : (Fe.Sonatina.H.Val.int 256 0).cells ≠ [] := by intro he; rw [he] at hlen; simp at hlen
    cases hcs : (Fe.Sonatina.H.Val.int 256 0).cells with
    | nil => exact absurd hcs hne
    | cons c rest =>
      have hc0 : c ∈ (Fe.Sonatina.H.Val.int 256 0).cells := hcs ▸ List.mem_cons_self
      simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hc0
      obtain ⟨_, _, rfl⟩ := hc0
      simp [Fe.Sonatina.H.fragsOf]
  rw [hfrags]
  have hwb : (uInt256OfByteArray ⟨(Fe.Sonatina.H.wordBytes 0).toList.toArray⟩).toNat = 0 := by
    have hba : (⟨(Fe.Sonatina.H.wordBytes 0).toList.toArray⟩ : ByteArray) = Fe.Sonatina.H.wordBytes 0 := by
      rw [Reasoning.Theory.byteArray_toList_eq, Array.toArray_toList]
    rw [hba, Fe.Sonatina.H.wordBytes, Reasoning.Theory.uInt256OfByteArray_toByteArray]
    rfl
  simp only [hwb, show (0 : Nat) < 2 ^ 256 by decide, ↓reduceIte]

private theorem tempBuf_store_cells {st : Fe.Sonatina.H.State} {objBlk b : Nat}
    (hobj : ObjBlock st objBlk 96) :
    let v : Fe.Sonatina.H.Val := .agg [.ptr b 0, .int 256 0, .int 256 0]
    let st' : Fe.Sonatina.H.State := st.write (.at objBlk 0) v.cells
    ObjBlock st' objBlk 96 ∧
    st'.cellsAt objBlk 0 32 = (Fe.Sonatina.H.Val.ptr b 0).cells ∧
    st'.cellsAt objBlk 64 32 = (Fe.Sonatina.H.Val.int 256 0).cells ∧
    (st'.cellsAt objBlk 0 32).all Fe.Sonatina.H.MByte.written = true ∧
    (st'.cellsAt objBlk 64 32).all Fe.Sonatina.H.MByte.written = true := by
  obtain ⟨blk, hblk, hkind, hblksz, hbytes, -⟩ := hobj
  let v : Fe.Sonatina.H.Val := .agg [.ptr b 0, .int 256 0, .int 256 0]
  let cs0 := (Fe.Sonatina.H.Val.ptr b 0).cells
  let cs1 := (Fe.Sonatina.H.Val.int 256 0).cells
  have hcs0_len : cs0.length = 32 := Fe.Sonatina.H.cells_length (.ptr b 0) rfl
  have hcs1_len : cs1.length = 32 := Fe.Sonatina.H.cells_length (.int 256 0) rfl
  have hv_cells : v.cells = cs0 ++ cs1 ++ cs1 := by
    simp [v, cs0, cs1, Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll, List.append_assoc]
  have hv_len : v.cells.length = 96 := by rw [hv_cells, List.length_append, List.length_append, hcs0_len, hcs1_len]
  have hblk' : ∃ blk', (st.write (.at objBlk 0) v.cells).blocks[objBlk]? = some blk' ∧
      blk'.kind = .obj ∧ blk'.size = 96 ∧ blk'.bytes.size = 96 := by
    rw [Fe.Sonatina.H.write_blocks_get?, hblk]
    simp only [↓reduceIte, Option.map_some]
    exact ⟨_, rfl, hkind, hblksz, by rw [Fe.Sonatina.H.foldl_set_size, hbytes]⟩
  obtain ⟨blk', hblk'eq, hkind', hsz', hbytes'⟩ := hblk'
  have hget_cell : ∀ i < 96, blk'.bytes.getD i (.byte 0) = v.cells.getD i (.byte 0) := by
    intro i hi
    have hblt : objBlk < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
    have hszle : 0 + v.cells.length ≤ st.blocks[objBlk].bytes.size := by
      have heq : st.blocks[objBlk] = blk := by simpa [Array.getElem?_eq_getElem hblt] using hblk
      rw [heq, hbytes, hv_len]
    have hcell := Fe.Sonatina.H.cell_write st objBlk 0 v.cells objBlk i hblt hszle
    simp only [Fe.Sonatina.H.State.cell, hblk'eq, Option.map_some, Option.getD_some, true_and, Nat.zero_le,
      ↓reduceIte, Nat.sub_zero] at hcell
    rw [hcell, List.getD_eq_getElem _ _ (by omega), List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hcells0 : (st.write (.at objBlk 0) v.cells).cellsAt objBlk 0 32 = cs0 := by
    unfold Fe.Sonatina.H.State.cellsAt; rw [hblk'eq]
    apply List.ext_getElem
    · simp [hcs0_len]
    · intro i hi1 hi2
      have hi : i < 32 := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [hget_cell i (by omega), hv_cells,
        List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_append, hcs0_len, hcs1_len]; omega),
        List.getElem_append_left (by rw [List.length_append, hcs0_len, hcs1_len]; omega),
        List.getElem_append_left (by omega)]
  have hcells2 : (st.write (.at objBlk 0) v.cells).cellsAt objBlk 64 32 = cs1 := by
    unfold Fe.Sonatina.H.State.cellsAt; rw [hblk'eq]
    apply List.ext_getElem
    · simp [hcs1_len]
    · intro i hi1 hi2
      have hi : i < 32 := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range]
      rw [hget_cell (64 + i) (by omega), hv_cells,
        List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_append, hcs0_len, hcs1_len]; omega),
        List.getElem_append_right (by rw [List.length_append, hcs0_len, hcs1_len]; omega)]
      simp [hcs0_len, hcs1_len]
  have hwr0 : cs0.all MByte.written = true := by
    simp only [cs0, Fe.Sonatina.H.Val.cells, List.all_eq_true, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; rfl
  have hwr1 : cs1.all MByte.written = true := by
    simp only [cs1, Fe.Sonatina.H.Val.cells, List.all_eq_true, List.mem_map]
    rintro _ ⟨i, _, rfl⟩; rfl
  exact ⟨⟨blk', hblk'eq, hkind', hsz', hbytes', by decide⟩,
    hcells0, hcells2, by rw [hcells0]; exact hwr0, by rw [hcells2]; exact hwr1⟩

private theorem hbody_objAlloc_step_sv {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {ty : Fe.Sonatina.Ty} {rest : List HStmt}
    {st : Fe.Sonatina.H.State} {bo : BOut} {n : Nat}
    (h : ExecBody S I env ({ dsts := dsts, inst := .objAlloc ty } :: rest) st bo)
    (hsz : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel ty = some n) :
    ∃ addr fresh env',
      Fe.Sonatina.H.AddrOk addr n ∧ fresh.length = n ∧
      bindVals S.module.structs env dsts [.ptr st.blocks.size 0] = some env' ∧
      ExecBody S I env' rest (st.allocObj n addr fresh) bo := by
  cases h with
  | step hst => simp [stepInst] at hst
  | exit hst => simp [stepInst] at hst
  | ub hst => simp [stepInst] at hst
  | alloca hst => simp at hst
  | malloc hst => simp at hst
  | exhausted hst => simp at hst
  | call hst => simp at hst
  | callHalt hst => simp at hst
  | objAlloc hs hsz' ha hf hb hrest =>
    cases hs; rw [hsz] at hsz'; cases hsz'
    exact ⟨_, _, _, ha, hf, hb, hrest⟩

private theorem steps_call_proj_yield_w {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {vRes : ValueId} {site : String}
    {callee : FuncId} {args : Array Fe.IR.Operand} {argv : Array Value}
    {fr0 caller' : Frame} {rest : List Frame} {s s0 s1 : InterpState} {w w1 : World}
    (hat : AtStmt fr blk ⟨sid, .define vRes (.call site callee args #[])⟩)
    (hargs : args.mapM (fun o => fr.value o.value) = (pure argv : InterpM Fe.EVM.Env World (Array Value)))
    (hbody : (nBodyOf P callee).isSome = true)
    (hent : EnterOk P host I callee argv #[] s w fr0 s0 w)
    (hsteps : Steps P host I ⟨fr0 :: { fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest⟩ s0 w
      ⟨caller' :: rest⟩ s1 w1) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨caller' :: rest⟩ s1 w1 := by
  unfold nBodyOf at hbody
  cases hfn' : P.funcs[callee]? with
  | none => simp [hfn'] at hbody
  | some fn =>
  rw [hfn'] at hbody
  cases hfk : fn.kind with
  | intrinsic _ _ _ _ => simp [hfk] at hbody
  | body ow pr dr res b =>
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, hargs, hfn', hfk, expectSome_some, pure_bind]
    rfl
  have hs2 : StepTo P host I ⟨{ fr with work := [.invoke vRes callee argv #[] #[]] } :: rest⟩ s w
      ⟨fr0 :: { fr with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest⟩ s0 w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork]
    have hE := hent; unfold EnterOk at hE
    simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
    rw [hE]
    simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  exact .step hs1 (.step hs2 hsteps)

private theorem step_end_nonMatching {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr suspended : Frame} {blk : Block} {sid : Nat} {acc sAcc : ValueId}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .«end» acc⟩)
    (hsess : fr.sessions = #[(sAcc, suspended, #[])])
    (hne : sAcc ≠ acc)
    (hbr : fr.borrows = #[]) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P host hat]
  have hbeq : (sAcc == acc) = false := beq_false_of_ne hne
  have hbrFind : (#[] : Array (ValueId × Nat)).find? (·.1 == acc) = none := rfl
  simp only [execStatement, statementWork, hsess, Array.find?_singleton, hbeq, Bool.false_eq_true,
    ↓reduceIte, hbr, next_eq hat.flags hat.block hat.stmt,
    StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
  rfl

private theorem setVal_roots_eq {fr : Frame} {rt0 rt1 : RootInfo} {nm1 : Option String}
    {r0 r1 : Option Ref} {v : ValueId} {val : Value}
    (hb : fr.body.roots = #[rt0, rt1]) (h0 : rt0.kind = .paramPlace 1) (h1 : rt1.kind = .localSlot nm1)
    (hr : fr.roots = #[r0, r1]) :
    (fr.setVal v val).roots = #[r0, r1] := by
  simp [Frame.setVal, hb, hr, h0, h1, Array.zip]

private theorem enterSendValue {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fid : FuncId} {b : Body} {arg0 arg3 : Value} {addr gas wei : Nat}
    {weiCid0 : Nat} {weiPath0 : List CellStep} {weiX0 : Value} {effects : Array (Nat × Ref)}
    {s : InterpState} {w : World} {rt0 rt1 : RootInfo}
    (hfn : bodyOf P fid = some b)
    (hIn : sendValueNInputsOk P b = true)
    (hrt0 : b.roots[0]? = some rt0) (hrt1 : b.roots[1]? = some rt1)
    (hpe0 : PlainErasedArg arg0)
    (harg3 : (arg3 = .ref (.cell weiCid0 weiPath0) ∧ s.cells[weiCid0]? = some (some weiX0) ∧
        weiX0.get weiPath0 = .ok (.agg #[.int wei])) ∨
      arg3 = .agg #[.int wei]) :
    ∃ (evmRef : Ref) (sE : InterpState) (weiCid : Nat) (weiPath : List CellStep) (weiX : Value),
      plainRef evmRef = true ∧
      s.cells.size + 2 ≤ sE.cells.size ∧
      (∀ i < s.cells.size, sE.cells[i]? = s.cells[i]?) ∧
      sE.cells[s.cells.size]? = some (some (.agg #[.int addr])) ∧
      sE.cells[s.cells.size + 1]? = some none ∧
      sE.cells[weiCid]? = some (some weiX) ∧
      weiX.get weiPath = .ok (.agg #[.int wei]) ∧
      weiCid ≠ s.cells.size + 1 ∧
      NoFlags b ∧
      let rootsArr : Array (Option Ref) := #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) [])]
      let fr0 : Frame :=
        ((({ func := fid, body := b, block := 0, stmt := 0,
             env := Array.replicate b.values.size none, roots := rootsArr,
             borrows := #[], pending := none, sessions := #[],
             flags := (b.drops.map (·.flags)).getD #[] } : Frame).setVal 0 (.ref evmRef)).setVal 1 (.int gas)).setVal 2 (.ref (.cell weiCid weiPath))
      EnterOk P host I fid #[arg0, .agg #[.int addr], .int gas, arg3] effects s w fr0 sE w := by
  unfold sendValueNInputsOk at hIn
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hrt0, hrt1] at hIn
  obtain ⟨⟨⟨⟨⟨⟨hent0, hpc⟩, hrtSz⟩, _⟩, hvsz⟩, hnfB⟩, ⟨hrt0K, hrt1K⟩, hInR⟩ := hIn
  have hnf : NoFlags b := simpleNoFlags_noFlags hnfB
  have hrootsL : b.roots.toList = [rt0, rt1] := by
    have hl : b.roots.toList.length = 2 := by simpa using hrtSz
    cases h : b.roots.toList with
    | nil => simp [h] at hl
    | cons r0 rs =>
      cases rs with
      | nil => simp [h] at hl
      | cons r1 rs' =>
        cases rs' with
        | cons _ _ => simp [h] at hl
        | nil =>
          have h0' : b.roots[0]? = some r0 := by rw [← Array.getElem?_toList, h]; rfl
          have h1' : b.roots[1]? = some r1 := by rw [← Array.getElem?_toList, h]; rfl
          rw [hrt0] at h0'; cases h0'; rw [hrt1] at h1'; cases h1'; rfl
  generalize hInL : b.inputs.toList = ins at hInR
  revert hInL
  split at hInR; swap; · intro _; cases hInR
  rename_i sp0 sp2 sp3 sp1
  intro hInL
  simp only [Bool.and_eq_true] at hInR
  obtain ⟨⟨h1_2_r0, hvi0C⟩, _⟩ := hInR
  cases hvi1 : b.values[1]? with
  | none => simp [hvi1] at h1_2_r0
  | some vi1 =>
    rw [hvi1] at h1_2_r0; simp only [Bool.and_eq_true] at h1_2_r0
    obtain ⟨⟨hnc1, hvf2⟩, hncR0⟩ := h1_2_r0
    cases hvi0 : b.values[0]? with
    | none => simp [hvi0] at hvi0C
    | some vi0 =>
      rw [hvi0] at hvi0C; dsimp only at hvi0C
      cases hti0 : P.types[vi0.ty]? with
      | none => simp [hti0] at hvi0C
      | some ti0 =>
        rw [hti0] at hvi0C
        cases htk0 : ti0.kind with
        | capability ck0 tgt0 =>
          cases hti1 : P.types[vi1.ty]? with
          | none => simp [hti1] at hnc1
          | some ti1 =>
            rw [hti1] at hnc1; dsimp only at hnc1
            cases htiR0 : P.types[rt0.ty]? with
            | none => simp [htiR0] at hncR0
            | some tiR0 =>
              rw [htiR0] at hncR0; dsimp only at hncR0
              unfold hasViewField at hvf2
              cases hvi2 : b.values[2]? with
              | none => simp [hvi2] at hvf2
              | some vi2 =>
                rw [hvi2] at hvf2; dsimp only at hvf2
                cases hti2 : P.types[vi2.ty]? with
                | none => simp [hti2] at hvf2
                | some ti2 =>
                  rw [hti2] at hvf2; dsimp only at hvf2
                  cases htk2 : ti2.kind with
                  | capability ck2 tgt2 =>
                    have hnb := hfn; unfold bodyOf nBodyOf at hnb
                    cases hfunc : P.funcs[fid]? with
                    | none => simp [hfunc] at hnb
                    | some func =>
                      rw [hfunc] at hnb
                      cases hfk : func.kind with
                      | intrinsic _ _ _ _ => simp [hfk] at hnb
                      | body ow pr dr res b' =>
                        simp [hfk] at hnb; subst b'
                        -- Push the 2 roots: rt0 (paramPlace 1) and rt1 (localSlot)
                        let sR0 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rt0.ty }
                        let sR : InterpState := { sR0 with cells := sR0.cells.push none, tys := sR0.tys.push rt1.ty }
                        have hsR_sz : sR.cells.size = s.cells.size + 2 := by simp [sR, sR0]
                        have hty0Some : P.types[vi0.ty]?.isSome = true := by simp [hti0]
                        have hcap0 : capTy P vi0.ty = true := by simp [capTy, hti0, htk0]
                        obtain ⟨evmRef, s1, hpr0, hs1_keep, hmat0⟩ :=
                          materialize_plainErased (P := P) (ty := vi0.ty) (arg := arg0) (s := sR) hty0Some hcap0 hpe0
                        have hs1_sz : s.cells.size + 2 ≤ s1.cells.size := by have := hs1_keep.1; omega
                        have hs1_lt : ∀ i < sR.cells.size, s1.cells[i]? = sR.cells[i]? := fun i hi =>
                          hs1_keep.2.1 i hi (.inr fun ⟨_, hm, _⟩ => nomatch hm)
                        have haddrCell1 : s1.cells[s.cells.size]? = some none := by
                          rw [hs1_lt s.cells.size (by omega)]
                          have h1 : (sR0.cells.push none)[s.cells.size]? = sR0.cells[s.cells.size]? := by
                            rw [Array.getElem?_push_lt (by simp [sR0]), Array.getElem?_eq_getElem (by simp [sR0])]
                          have h2 : (s.cells.push none)[s.cells.size]? = some none :=
                            Array.getElem?_push_size
                          exact h1.trans h2
                        have hbufCell1 : s1.cells[s.cells.size + 1]? = some none := by
                          rw [hs1_lt (s.cells.size + 1) (by omega)]
                          have hsz0 : s.cells.size + 1 = sR0.cells.size := by simp [sR0]
                          show (sR0.cells.push none)[s.cells.size + 1]? = some none
                          rw [hsz0]; exact Array.getElem?_push_size
                        have hs1_orig : ∀ i < s.cells.size, s1.cells[i]? = s.cells[i]? := by
                          intro i hi
                          rw [hs1_lt i (by omega)]
                          have h1 : (sR0.cells.push none)[i]? = sR0.cells[i]? := by
                            rw [Array.getElem?_push_lt (by simp [sR0]; omega), Array.getElem?_eq_getElem (by simp [sR0]; omega)]
                          have h2 : (s.cells.push none)[i]? = s.cells[i]? := by
                            rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
                          exact h1.trans h2
                        let rootsArr : Array (Option Ref) := #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) [])]
                        have hrootsAny : ∀ (f : RootInfo → InterpM Fe.EVM.Env World (Option Ref)),
                            (∀ rt : RootInfo, (match rt.kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true →
                              f rt = some <$> (Ref.cell · []) <$> newCell rt.ty none) →
                            ((b.roots.mapM f).run s).run =
                              pure (.ok (rootsArr, sR)) := by
                          intro f hf
                          rw [Array.mapM_eq_mapM_toList, hrootsL]
                          simp only [List.mapM_cons, List.mapM_nil,
                            hf rt0 (by cases hk : rt0.kind <;> simp [hk] at hrt0K ⊢),
                            hf rt1 (by cases hk : rt1.kind <;> simp [hk] at hrt1K ⊢)]
                          have hszP : s.cells.size + 1 = (s.cells.push none).size := by simp
                          dsimp only [rootsArr]; rw [hszP]; rfl
                        -- Materialize arg3 (either existing .ref (.cell ...) or owned .agg #[.int wei])
                        have hstep2 : ∃ s2 weiCid weiPath weiX,
                            s.cells.size + 2 ≤ s2.cells.size ∧
                            (∀ i < s1.cells.size, s2.cells[i]? = s1.cells[i]?) ∧
                            s2.cells[weiCid]? = some (some weiX) ∧
                            weiX.get weiPath = .ok (.agg #[.int wei]) ∧
                            weiCid ≠ s.cells.size ∧ weiCid ≠ s.cells.size + 1 ∧
                            (((materialize P vi2.ty arg3 : InterpM Fe.EVM.Env World Value).run s1).run) =
                              pure (.ok (.ref (.cell weiCid weiPath), s2)) := by
                          rcases harg3 with ⟨rfl, hwc, hwg⟩ | rfl
                          · have hltW : weiCid0 < s.cells.size := (Array.getElem?_eq_some_iff.mp hwc).1
                            refine ⟨s1, weiCid0, weiPath0, weiX0, hs1_sz, fun _ _ => rfl,
                              (hs1_orig weiCid0 hltW).trans hwc, hwg, by omega, by omega, ?_⟩
                            unfold materialize typeInfo
                            rw [hti2]; simp only [expectSome_some, pure_bind, htk2]; rfl
                          · let s2 : InterpState := { s1 with cells := s1.cells.push (some (.agg #[.int wei])), tys := s1.tys.push tgt2 }
                            refine ⟨s2, s1.cells.size, [], .agg #[.int wei], by simp [s2]; omega,
                              fun i hi => by dsimp only [s2]; rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi],
                              by dsimp only [s2]; exact Array.getElem?_push_size, rfl, by omega, by omega, ?_⟩
                            unfold materialize typeInfo
                            rw [hti2]; simp only [expectSome_some, pure_bind, htk2, newCell,
                              StateT.run_bind, ExceptT.run_bind]; rfl
                        obtain ⟨s2, weiCid, weiPath, weiX, hs2_sz, hs2_lt, hweiCell2, hweiGet2, hweiNe0, hweiNe1, hmat2⟩ := hstep2
                        have hltAddr : s.cells.size < s2.cells.size := by omega
                        have haddrCell2 : s2.cells[s.cells.size]? = some none :=
                          (hs2_lt s.cells.size (by omega)).trans haddrCell1
                        have hbufCell2 : s2.cells[s.cells.size + 1]? = some none :=
                          (hs2_lt (s.cells.size + 1) (by omega)).trans hbufCell1
                        let sE : InterpState := { s2 with cells := s2.cells.set s.cells.size (some (.agg #[.int addr])) hltAddr }
                        refine ⟨evmRef, sE, weiCid, weiPath, weiX, hpr0, by simp [sE, hs2_sz], ?_, ?_, ?_, ?_, hweiGet2, hweiNe1, hnf, ?_⟩
                        · intro i hi
                          have hne : s.cells.size ≠ i := by omega
                          dsimp only [sE]
                          rw [Array.getElem?_set_ne hltAddr hne, hs2_lt i (by omega), hs1_orig i hi]
                        · simp [sE, hltAddr]
                        · have hne : s.cells.size ≠ s.cells.size + 1 := by omega
                          dsimp only [sE]
                          rw [Array.getElem?_set_ne hltAddr hne]
                          exact hbufCell2
                        · dsimp only [sE]
                          rw [Array.getElem?_set_ne hltAddr hweiNe0.symm]
                          exact hweiCell2
                        · -- EnterOk proof
                          have hmat1' : (materialize P vi1.ty (.int gas) : InterpM Fe.EVM.Env World Value) = pure (.int gas) :=
                            materialize_nonCap (by simp [hti1]) (by simp [capTy, hti1]; cases h : ti1.kind <;> simp [h] at hnc1 ⊢)
                          have hmat3' : (materialize P rt0.ty (.agg #[.int addr]) : InterpM Fe.EVM.Env World Value) = pure (.agg #[.int addr]) :=
                            materialize_nonCap (by simp [htiR0]) (by simp [capTy, htiR0]; cases h : tiR0.kind <;> simp [h] at hncR0 ⊢)
                          have hwriteCell : (((writeCell s.cells.size [] (.agg #[.int addr]) : InterpM Fe.EVM.Env World Unit).run s2).run) = pure (Except.ok ((), sE)) := by
                            rw [writeCell_run hltAddr]
                            simp [InterpState.setCell, Array.setIfInBounds, hltAddr, sE]
                          let frInit : Frame :=
                            { func := fid, body := b, block := 0, stmt := 0,
                              env := Array.replicate b.values.size none, roots := rootsArr,
                              borrows := #[], pending := none, sessions := #[],
                              flags := (b.drops.map (·.flags)).getD #[] }
                          have hv2lt : 2 < b.values.size := (Array.getElem?_eq_some_iff.mp hvi2).1
                          have hflInit : (({ func := fid, body := b, block := 0, stmt := 0, env := Array.replicate b.values.size none, roots := rootsArr, borrows := #[], pending := none, sessions := #[], flags := (b.drops.map (·.flags)).getD #[] } : Frame).applyFlags (.blockStart 0) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
                            applyFlags_eq (fr := frInit) hnf _
                          have hdef0 : (frInit.define 0 (.ref evmRef) : InterpM Fe.EVM.Env World Frame) = pure (frInit.setVal 0 (.ref evmRef)) :=
                            define_eq (fr := frInit) (by show 0 < (Array.replicate b.values.size (none : Option Value)).size; simp; omega)
                          have hdef1 : ((frInit.setVal 0 (.ref evmRef)).define 1 (.int gas) : InterpM Fe.EVM.Env World Frame) =
                              pure ((frInit.setVal 0 (.ref evmRef)).setVal 1 (.int gas)) :=
                            define_eq (fr := frInit.setVal 0 (.ref evmRef)) (by rw [Frame.setVal_env_size]; show 1 < (Array.replicate b.values.size (none : Option Value)).size; simp; omega)
                          have hdef2 : (((frInit.setVal 0 (.ref evmRef)).setVal 1 (.int gas)).define 2 (.ref (.cell weiCid weiPath)) : InterpM Fe.EVM.Env World Frame) =
                              pure (((frInit.setVal 0 (.ref evmRef)).setVal 1 (.int gas)).setVal 2 (.ref (.cell weiCid weiPath))) :=
                            define_eq (fr := (frInit.setVal 0 (.ref evmRef)).setVal 1 (.int gas)) (by rw [Frame.setVal_env_size, Frame.setVal_env_size]; show 2 < (Array.replicate b.values.size (none : Option Value)).size; simp; omega)
                          have ha0 : (#[arg0, .agg #[.int addr], .int gas, arg3] : Array Value)[0]? = some arg0 := rfl
                          have ha1 : (#[arg0, .agg #[.int addr], .int gas, arg3] : Array Value)[1]? = some (.agg #[.int addr]) := rfl
                          have ha2 : (#[arg0, .agg #[.int addr], .int gas, arg3] : Array Value)[2]? = some (.int gas) := rfl
                          have ha3 : (#[arg0, .agg #[.int addr], .int gas, arg3] : Array Value)[3]? = some arg3 := rfl
                          have hrootsEqB : b.roots = #[rt0, rt1] := by
                            have := congrArg List.toArray hrootsL; simpa using this
                          have hroots3 : (((frInit.setVal 0 (.ref evmRef)).setVal 1 (.int gas)).setVal 2 (.ref (.cell weiCid weiPath))).roots[0]? =
                              some (some (.cell s.cells.size [])) := by
                            cases h0k : rt0.kind <;> (try simp [h0k] at hrt0K)
                            all_goals (cases h1k : rt1.kind <;> (try simp [h1k] at hrt1K))
                            all_goals simp [Frame.setVal, frInit, rootsArr, hrootsEqB, h0k, h1k]
                          have hfrInitB : frInit.body = b := rfl
                          unfold EnterOk enter
                          simp only [hfunc, hfk, hpc, show (#[arg0, .agg #[.int addr], .int gas, arg3] : Array Value).size = 4 from rfl,
                            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, expectSome_some, pure_bind]
                          simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
                          rw [hrootsAny _ (fun rt hrt => by cases hk : rt.kind <;> simp [hk] at hrt ⊢)]
                          simp only [Fe.M.exec_pure, hent0, hflInit, StateT.run_pure, ExceptT.run_pure, pure_bind]
                          rw [← Array.foldlM_toList, hInL]
                          simp only [List.foldlM_cons, List.foldlM_nil, ha0, ha1, ha2, ha3, expectSome_some,
                            Frame.valueTy, hfrInitB, hvi0, map_pure, pure_bind]
                          rcases arg0 with _ | _ | _ | _ | _ | _ | r0 | _
                          all_goals try (rcases r0 with _ | ⟨sp0', _, _⟩ | _)
                          all_goals try cases sp0'
                          all_goals (
                            simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
                            rw [hmat0]
                            simp only [Fe.M.exec_pure, hdef0, StateT.run_pure, ExceptT.run_pure, pure_bind,
                              Frame.setVal_body, hfrInitB, hvi1, expectSome_some, map_pure,
                              hmat1', hdef1, hvi2]
                            rcases harg3 with ⟨h3eq, _, _⟩ | h3eq
                            all_goals (
                              simp only [h3eq, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
                              rw [h3eq] at hmat2
                              rw [hmat2]
                              simp only [Fe.M.exec_pure, hdef2, StateT.run_pure, ExceptT.run_pure, pure_bind,
                                hrt0, hroots3, expectSome_some, map_pure, hmat3']
                              simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
                              rw [hwriteCell]
                              simp only [Fe.M.exec_pure, StateT.run_pure, ExceptT.run_pure]
                              rfl))
                  | _ => simp [htk2] at hvf2
        | _ => simp [htk0] at hvi0C

/-- N-side prefix of `send_value` (stmts 0..3): `emptyN`, `forward`, `store root 1`, `drop n3` (noop). -/
private theorem sendValueN_prefix {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fid emptyN : FuncId} {b : Body} {blk : Block}
    {sid0 sid1 sid2 sidD3 : Nat} {n3 n4 : ValueId} {csE : String} {f3 op4 : Fe.IR.Operand}
    {tyS1 : TypeId} {rt0 rt1 : RootInfo} {nm1 : Option String}
    {addrCid bufCid e1Addr : Nat} {evmRef : Ref} {gas : Nat}
    {weiCid : Nat} {weiPath : List CellStep} {rest : List Frame}
    {fr0 : Frame} {sE : InterpState} {w w1 : World}
    (hnf : NoFlags b)
    (hroots : b.roots = #[rt0, rt1]) (hrt0k : rt0.kind = .paramPlace 1) (hrt1k : rt1.kind = .localSlot nm1)
    (hblk : b.blocks[0]? = some blk)
    (h0 : blk.statements[0]? = some ⟨sid0, .define n3 (.call csE emptyN #[] #[])⟩)
    (h1 : blk.statements[1]? = some ⟨sid1, .define n4 (.forward f3)⟩)
    (h2 : blk.statements[2]? = some ⟨sid2, .store ⟨.root 1, #[], tyS1⟩ op4⟩)
    (h3 : blk.statements[3]? = some ⟨sidD3, .drop (.value n3)⟩)
    (hf3 : f3.value = n3) (hop4 : op4.value = n4)
    (hnd : [0, 1, 2, n3, n4].Nodup)
    (hn3 : n3 < b.values.size) (hn4 : n4 < b.values.size)
    (hemptyBody : (nBodyOf P emptyN).isSome = true)
    (hdrop3 : dropNoopOk b sidD3 = true)
    (hbufCell : sE.cells[bufCid]? = some none)
    (h0_fn : fr0.func = fid) (h0_b : fr0.body = b) (h0_blk : fr0.block = 0) (h0_st : fr0.stmt = 0)
    (h0_w : fr0.work = []) (h0_br : fr0.borrows = #[]) (h0_ss : fr0.sessions = #[])
    (h0_pn : fr0.pending = none)
    (h0_rt : fr0.roots = #[some (.cell addrCid []), some (.cell bufCid [])])
    (h0_sz : fr0.env.size = b.values.size)
    (h0_0 : fr0.env[0]? = some (some (.ref evmRef)))
    (h0_1 : fr0.env[1]? = some (some (.int gas)))
    (h0_2 : fr0.env[2]? = some (some (.ref (.cell weiCid weiPath))))
    (hretEmpty : ReturnsTo P (specHost regionLen creations) I emptyN #[] #[]
      ({ fr0 with work := [], pending := some ⟨.define n3, #[]⟩ } :: rest) sE w
      (.agg #[.ptr e1Addr, .int 0, .int 0]) sE w1) :
    let sB : InterpState := { sE with cells := sE.cells.set bufCid (some (.agg #[.ptr e1Addr, .int 0, .int 0])) (Array.getElem?_eq_some_iff.mp hbufCell).1 }
    ∃ fr4 : Frame,
      Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ sE w ⟨fr4 :: rest⟩ sB w1 ∧
      fr4.func = fid ∧ fr4.body = b ∧ fr4.block = 0 ∧ fr4.stmt = 4 ∧ fr4.work = [] ∧
      fr4.borrows = #[] ∧ fr4.sessions = #[] ∧ fr4.pending = none ∧
      fr4.roots = #[some (.cell addrCid []), some (.cell bufCid [])] ∧ fr4.env.size = b.values.size ∧
      fr4.env[0]? = some (some (.ref evmRef)) ∧
      fr4.env[1]? = some (some (.int gas)) ∧
      fr4.env[2]? = some (some (.ref (.cell weiCid weiPath))) := by
  intro sB
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hblk0 : fr0.body.blocks[fr0.block]? = some blk := by rw [h0_b, h0_blk]; exact hblk
  have hs0 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
    (AtStmt.mk (fr := fr0) (h0_b ▸ hnf) hblk0 (by rw [h0_st]; exact h0) h0_w)
    (by simp) hemptyBody (by rw [h0_sz]; exact hn3) h0_pn hretEmpty (rest := rest)
  let fr1 := (fr0.setVal n3 (.agg #[.ptr e1Addr, .int 0, .int 0])).succ
  have hsz1 : fr1.env.size = b.values.size := by dsimp only [fr1, Frame.succ]; rw [Frame.setVal_env_size, h0_sz]
  have hs1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (AtStmt.mk (fr := fr1) (by simp [fr1, Frame.succ, h0_b]; exact hnf)
      (by simp [fr1, Frame.succ, h0_b, h0_blk]; exact hblk)
      (by simp [fr1, Frame.succ, h0_st]; exact h1) rfl)
    (by rw [hf3]; dsimp only [fr1, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [h0_sz]; exact hn3))
    (by rw [hsz1]; exact hn4) (rest := rest) (s := sE) (w := w1)
  let fr2 := (fr1.setVal n4 (.agg #[.ptr e1Addr, .int 0, .int 0])).succ
  have hsz2 : fr2.env.size = b.values.size := by dsimp only [fr2, Frame.succ]; rw [Frame.setVal_env_size, hsz1]
  have hrtFr1 : fr1.roots = #[some (.cell addrCid []), some (.cell bufCid [])] := by
    dsimp only [fr1, Frame.succ]; exact setVal_roots_eq (by rw [h0_b]; exact hroots) hrt0k hrt1k h0_rt
  have hrtFr2 : fr2.roots = #[some (.cell addrCid []), some (.cell bufCid [])] := by
    dsimp only [fr2, Frame.succ]; exact setVal_roots_eq (by simp [fr1, Frame.succ, h0_b]; exact hroots) hrt0k hrt1k hrtFr1
  have hs2 := steps_store_root (P := P) (host := specHost regionLen creations) (I := I)
    (AtStmt.mk (fr := fr2) (by simp [fr2, fr1, Frame.succ, h0_b]; exact hnf)
      (by simp [fr2, fr1, Frame.succ, h0_b, h0_blk]; exact hblk)
      (by simp [fr2, fr1, Frame.succ, h0_st]; exact h2) rfl)
    (ridx := 1) (rt := rt1) (c := bufCid) (by simp [fr2, fr1, Frame.succ, h0_b, hroots]) (by rw [hrtFr2]; rfl)
    (by rw [hop4]; dsimp only [fr2, Frame.succ]; exact Fe.Link2.setVal_env_self (by rw [hsz1]; exact hn4))
    hbufCell (rest := rest) (w := w1)
  let fr3 := fr2.succ
  have hvi3 : fr3.body.values[n3]? = some (b.values[n3]'hn3) := by
    simp [fr3, fr2, fr1, Frame.succ, h0_b, Array.getElem?_eq_getElem hn3]
  have hval3 : fr3.env[n3]? = some (some (.agg #[.ptr e1Addr, .int 0, .int 0])) := by
    dsimp only [fr3, fr2, fr1, Frame.succ]
    rw [setVal_env_ne hnd.2.2.2.1.1]
    exact Fe.Link2.setVal_env_self (by rw [h0_sz]; exact hn3)
  have hs3 := steps_drop_value_noop (P := P) (host := specHost regionLen creations) (I := I)
    (AtStmt.mk (fr := fr3) (by simp [fr3, fr2, fr1, Frame.succ, h0_b]; exact hnf)
      (by simp [fr3, fr2, fr1, Frame.succ, h0_b, h0_blk]; exact hblk)
      (by simp [fr3, fr2, fr1, Frame.succ, h0_st]; exact h3) rfl)
    (by simp [fr3, fr2, fr1, Frame.succ, h0_b]; exact hdrop3) hvi3 hval3 (rest := rest) (s := sB) (w := w1)
  refine ⟨fr3.succ, hs0.trans (.step hs1 (hs2.trans hs3)),
    h0_fn, h0_b, h0_blk, by simp [fr3, fr2, fr1, Frame.succ, h0_st], rfl,
    h0_br, h0_ss, h0_pn, hrtFr2, hsz2, ?_, ?_, ?_⟩
  · dsimp only [fr3, fr2, fr1, Frame.succ]
    rw [setVal_env_ne hnd.1.2.2.2.1, setVal_env_ne hnd.1.2.2.1]; exact h0_0
  · dsimp only [fr3, fr2, fr1, Frame.succ]
    rw [setVal_env_ne hnd.2.1.2.2.1, setVal_env_ne hnd.2.1.2.1]; exact h0_1
  · dsimp only [fr3, fr2, fr1, Frame.succ]
    rw [setVal_env_ne hnd.2.2.1.2.1, setVal_env_ne hnd.2.2.1.1]; exact h0_2

/-- N-side middle of `send_value` (stmts 4..7): `sliceEmptyN` yield, `borrow root 1`,
    `makeView root 0`, `makeView capTarget n5`. -/
private theorem sendValueN_mid {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fid sliceEmptyN : FuncId} {b : Body} {blk : Block}
    {sid4 sid5 sid6 sid7 : Nat} {n5 n6 n7 n8 : ValueId} {csSE : String}
    {tyB1 tyV0 tyV5 : TypeId} {lB1 : Option AddressSpace}
    {addrCid bufCid slCid : Nat} {evmRef : Ref} {gas : Nat}
    {weiCid : Nat} {weiPath : List CellStep} {rest : List Frame}
    {rt0 rt1 : RootInfo} {nm1 : Option String} {fr4 suspended : Frame} {sB sSl : InterpState} {w1 w2 : World}
    (hnf : NoFlags b)
    (hroots : b.roots = #[rt0, rt1]) (hrt0k : rt0.kind = .paramPlace 1) (hrt1k : rt1.kind = .localSlot nm1)
    (hblk : b.blocks[0]? = some blk)
    (h4 : blk.statements[4]? = some ⟨sid4, .define n5 (.call csSE sliceEmptyN #[] #[])⟩)
    (h5 : blk.statements[5]? = some ⟨sid5, .define n6 (.borrow ⟨.root 1, #[], tyB1⟩ .mut lB1)⟩)
    (h6 : blk.statements[6]? = some ⟨sid6, .define n7 (.makeView ⟨.root 0, #[], tyV0⟩ .read)⟩)
    (h7 : blk.statements[7]? = some ⟨sid7, .define n8 (.makeView ⟨.capabilityTarget n5, #[], tyV5⟩ .read)⟩)
    (hnd : [0, 1, 2, n5, n6, n7, n8].Nodup)
    (hn5 : n5 < b.values.size) (hn6 : n6 < b.values.size) (hn7 : n7 < b.values.size) (hn8 : n8 < b.values.size)
    (hct5 : hasCapTarget P b n5 = true)
    (hseBody : (nBodyOf P sliceEmptyN).isSome = true)
    (h4_fn : fr4.func = fid) (h4_b : fr4.body = b) (h4_blk : fr4.block = 0) (h4_st : fr4.stmt = 4)
    (h4_w : fr4.work = []) (h4_br : fr4.borrows = #[]) (_h4_ss : fr4.sessions = #[])
    (_h4_pn : fr4.pending = none)
    (h4_rt : fr4.roots = #[some (.cell addrCid []), some (.cell bufCid [])])
    (h4_sz : fr4.env.size = b.values.size)
    (h4_0 : fr4.env[0]? = some (some (.ref evmRef)))
    (h4_1 : fr4.env[1]? = some (some (.int gas)))
    (h4_2 : fr4.env[2]? = some (some (.ref (.cell weiCid weiPath))))
    (hYield : ∃ frSE, EnterOk P (specHost regionLen creations) I sliceEmptyN #[] #[] sB w1 frSE sB w1 ∧
      Steps P (specHost regionLen creations) I
        ⟨frSE :: { fr4 with work := [], pending := some ⟨.define n5, #[]⟩ } :: rest⟩ sB w1
        ⟨({ fr4 with work := [], pending := none, sessions := #[(n5, suspended, #[])] }.setVal n5 (.ref (.cell slCid []))).succ :: rest⟩ sSl w2) :
    ∃ fr8 : Frame,
      Steps P (specHost regionLen creations) I ⟨fr4 :: rest⟩ sB w1 ⟨fr8 :: rest⟩ sSl w2 ∧
      fr8.func = fid ∧ fr8.body = b ∧ fr8.block = 0 ∧ fr8.stmt = 8 ∧ fr8.work = [] ∧
      fr8.borrows = #[] ∧ fr8.sessions = #[(n5, suspended, #[])] ∧ fr8.pending = none ∧
      fr8.roots = #[some (.cell addrCid []), some (.cell bufCid [])] ∧
      fr8.env.size = b.values.size ∧
      fr8.env[0]? = some (some (.ref evmRef)) ∧
      fr8.env[1]? = some (some (.int gas)) ∧
      fr8.env[2]? = some (some (.ref (.cell weiCid weiPath))) ∧
      fr8.env[n6]? = some (some (.ref (.cell bufCid []))) ∧
      fr8.env[n7]? = some (some (.ref (.cell addrCid []))) ∧
      fr8.env[n8]? = some (some (.ref (.cell slCid []))) := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨frSE, hentSE, hstepsSE⟩ := hYield
  have hblk4 : fr4.body.blocks[fr4.block]? = some blk := by rw [h4_b, h4_blk]; exact hblk
  have hs4 := steps_call_proj_yield_w (P := P) (host := specHost regionLen creations) (I := I)
    (AtStmt.mk (fr := fr4) (h4_b ▸ hnf) hblk4 (by rw [h4_st]; exact h4) h4_w)
    (by simp) hseBody hentSE hstepsSE
  have hrt0 : b.roots[0]? = some rt0 := by rw [hroots]; rfl
  have hrt1 : b.roots[1]? = some rt1 := by rw [hroots]; rfl
  let fr5 : Frame := ({ fr4 with work := [], pending := none, sessions := #[(n5, suspended, #[])] }.setVal n5 (.ref (.cell slCid []))).succ
  have hrt5 : fr5.roots = #[some (.cell addrCid []), some (.cell bufCid [])] := by
    dsimp only [fr5, Frame.succ]; exact setVal_roots_eq (by rw [h4_b]; exact hroots) hrt0k hrt1k h4_rt
  have hsz5 : fr5.env.size = b.values.size := by simp [fr5, Frame.succ, Frame.setVal, h4_sz]
  have hs5 := steps_borrow_root_mut (P := P) (host := specHost regionLen creations) (I := I)
    (AtStmt.mk (fr := fr5) (by simp [fr5, Frame.succ, h4_b]; exact hnf)
      (by simp [fr5, Frame.succ, h4_b, h4_blk]; exact hblk)
      (by simp [fr5, Frame.succ, h4_st]; exact h5) rfl)
    (ridx := 1) (c := bufCid) (by simp [fr5, Frame.succ, h4_b]; exact hrt1)
    (by rw [hrt5]; rfl) (by rw [hsz5]; exact hn6)
    (rest := rest) (s := sSl) (w := w2)
  let fr6 : Frame := (fr5.setVal n6 (.ref (.cell bufCid []))).succ
  have hrt6 : fr6.roots = #[some (.cell addrCid []), some (.cell bufCid [])] := by
    dsimp only [fr6, Frame.succ]; exact setVal_roots_eq (by simp [fr5, Frame.succ, h4_b]; exact hroots) hrt0k hrt1k hrt5
  have hsz6 : fr6.env.size = b.values.size := by simp [fr6, Frame.succ, Frame.setVal, hsz5]
  have hs6 := steps_makeView_root (P := P) (host := specHost regionLen creations) (I := I)
    (AtStmt.mk (fr := fr6) (by simp [fr6, fr5, Frame.succ, h4_b]; exact hnf)
      (by simp [fr6, fr5, Frame.succ, h4_b, h4_blk]; exact hblk)
      (by simp [fr6, fr5, Frame.succ, h4_st]; exact h6) rfl)
    (ridx := 0) (c := addrCid) (by simp [fr6, fr5, Frame.succ, h4_b]; exact hrt0)
    (by rw [hrt6]; rfl) (by rw [hsz6]; exact hn7)
    (rest := rest) (s := sSl) (w := w2)
  let fr7 : Frame := (fr6.setVal n7 (.ref (.cell addrCid []))).succ
  have hrt7 : fr7.roots = #[some (.cell addrCid []), some (.cell bufCid [])] := by
    dsimp only [fr7, Frame.succ]; exact setVal_roots_eq (by simp [fr6, fr5, Frame.succ, h4_b]; exact hroots) hrt0k hrt1k hrt6
  have hsz7 : fr7.env.size = b.values.size := by simp [fr7, Frame.succ, Frame.setVal, hsz6]
  obtain ⟨vi5, ci5, ck5, inner5, hvi5, hci5, hck5⟩ := hasCapTarget_spec hct5
  have h7_n5 : fr7.env[n5]? = some (some (.ref (.cell slCid []))) := by
    dsimp only [fr7, fr6, fr5, Frame.succ]
    rw [setVal_env_ne hnd.2.2.2.1.2.1, setVal_env_ne hnd.2.2.2.1.1]
    exact Fe.Link2.setVal_env_self (by simpa [h4_sz] using hn5)
  have hs7 := Events.steps_makeView_capTarget (P := P) (host := specHost regionLen creations) (I := I)
    (AtStmt.mk (fr := fr7) (by simp [fr7, fr6, fr5, Frame.succ, h4_b]; exact hnf)
      (by simp [fr7, fr6, fr5, Frame.succ, h4_b, h4_blk]; exact hblk)
      (by simp [fr7, fr6, fr5, Frame.succ, h4_st]; exact h7) rfl)
    (by simp [fr7, fr6, fr5, Frame.succ, h4_b]; exact hvi5) hci5 hck5 h7_n5 (by rw [hsz7]; exact hn8)
    (rest := rest) (s := sSl) (w := w2)
  let fr8 : Frame := (fr7.setVal n8 (.ref (.cell slCid []))).succ
  have hrt8 : fr8.roots = #[some (.cell addrCid []), some (.cell bufCid [])] := by
    dsimp only [fr8, Frame.succ]; exact setVal_roots_eq (by simp [fr7, fr6, fr5, Frame.succ, h4_b]; exact hroots) hrt0k hrt1k hrt7
  refine ⟨fr8, hs4.trans (hs5.trans (hs6.trans hs7)),
    h4_fn, h4_b, h4_blk, by simp [fr8, fr7, fr6, fr5, Frame.succ, h4_st], rfl,
    h4_br, rfl, rfl, hrt8,
    by simp [fr8, Frame.succ, Frame.setVal, hsz7],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [fr8, fr7, fr6, fr5, Frame.succ]
    rw [setVal_env_ne hnd.1.2.2.2.2.2.1, setVal_env_ne hnd.1.2.2.2.2.1,
      setVal_env_ne hnd.1.2.2.2.1, setVal_env_ne hnd.1.2.2.1]
    exact h4_0
  · dsimp only [fr8, fr7, fr6, fr5, Frame.succ]
    rw [setVal_env_ne hnd.2.1.2.2.2.2.1, setVal_env_ne hnd.2.1.2.2.2.1,
      setVal_env_ne hnd.2.1.2.2.1, setVal_env_ne hnd.2.1.2.1]
    exact h4_1
  · dsimp only [fr8, fr7, fr6, fr5, Frame.succ]
    rw [setVal_env_ne hnd.2.2.1.2.2.2.1, setVal_env_ne hnd.2.2.1.2.2.1,
      setVal_env_ne hnd.2.2.1.2.1, setVal_env_ne hnd.2.2.1.1]
    exact h4_2
  · dsimp only [fr8, fr7, fr6, Frame.succ]
    rw [setVal_env_ne hnd.2.2.2.2.1.2.1, setVal_env_ne hnd.2.2.2.2.1.1]
    exact Fe.Link2.setVal_env_self (by rw [hsz5]; exact hn6)
  · dsimp only [fr8, fr7, Frame.succ]
    rw [setVal_env_ne hnd.2.2.2.2.2.1.1]
    exact Fe.Link2.setVal_env_self (by rw [hsz6]; exact hn7)
  · dsimp only [fr8, Frame.succ]
    exact Fe.Link2.setVal_env_self (by rw [hsz7]; exact hn8)

/-- N-side suffix of `send_value` (stmts 8..11 + return): `rawN`, `end n6`, `end n5`,
    `drop root 1` (`memBufferDropZeroN_sound`), return `n9`. -/
private theorem sendValueN_suffix {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fid rawN dropN : FuncId} {b : Body} {blk : Block}
    {sid8 sid9 sid10 sidD1 : Nat} {n5 n6 n7 n8 n9 : ValueId} {csR : String}
    {argsR : Array Fe.IR.Operand} {nret : Fe.IR.Operand}
    {tyD1 : TypeId} {tiD1 : TypeInfo} {rt0 rt1 : RootInfo} {nm1 : Option String}
    {addrCid bufCid slCid e1Addr : Nat} {evmRef : Ref} {gas : Nat}
    {weiCid : Nat} {weiPath : List CellStep} {rest : List Frame}
    {fr8 suspended : Frame} {sSl : InterpState} {w2 : World}
    (hnf : NoFlags b)
    (hblk : b.blocks[0]? = some blk)
    (h8 : blk.statements[8]? = some ⟨sid8, .define n9 (.call csR rawN argsR #[])⟩)
    (h9 : blk.statements[9]? = some ⟨sid9, .«end» n6⟩)
    (h10 : blk.statements[10]? = some ⟨sid10, .«end» n5⟩)
    (h11 : blk.statements[11]? = some ⟨sidD1, .drop (.place ⟨.root 1, #[], tyD1⟩)⟩)
    (h12 : blk.statements[12]? = none)
    (htm : blk.terminator = .return (some nret))
    (hcallR : callArgsIs argsR #[] [0, n7, 1, 2, n8, n6] = true)
    (hnret : nret.value = n9)
    (hne56 : n5 ≠ n6)
    (hn9 : n9 < b.values.size)
    (hrawBody : (nBodyOf P rawN).isSome = true)
    (hdrop1 : dropSingleOk b sidD1 = true)
    (htiD1 : P.types[tyD1]? = some tiD1) (hglD1 : tiD1.dropGlue = true)
    (hdiD1 : tiD1.dropImpl = some dropN)
    (hroots : b.roots = #[rt0, rt1]) (hrt0k : rt0.kind = .paramPlace 1) (hrt1k : rt1.kind = .localSlot nm1)
    (hdropZeroOk : memBufferDropZeroNOk P dropN tyD1 = true)
    (_h8_fn : fr8.func = fid) (h8_b : fr8.body = b) (h8_blk : fr8.block = 0) (h8_st : fr8.stmt = 8)
    (h8_w : fr8.work = []) (h8_br : fr8.borrows = #[]) (h8_ss : fr8.sessions = #[(n5, suspended, #[])]) (h8_pn : fr8.pending = none)
    (h8_rt : fr8.roots = #[some (.cell addrCid []), some (.cell bufCid [])])
    (h8_sz : fr8.env.size = b.values.size)
    (h8_0 : fr8.env[0]? = some (some (.ref evmRef)))
    (h8_1 : fr8.env[1]? = some (some (.int gas)))
    (h8_2 : fr8.env[2]? = some (some (.ref (.cell weiCid weiPath))))
    (h8_6 : fr8.env[n6]? = some (some (.ref (.cell bufCid []))))
    (h8_7 : fr8.env[n7]? = some (some (.ref (.cell addrCid []))))
    (h8_8 : fr8.env[n8]? = some (some (.ref (.cell slCid []))))
    (hResume : ∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
      cEnd.pending = some ⟨.slide, #[]⟩ →
      NoFlags cEnd.body →
      (∃ blk' st', cEnd.body.blocks[cEnd.block]? = some blk' ∧ blk'.statements[cEnd.stmt]? = some st') →
      Steps P (specHost regionLen creations) I ⟨suspended :: cEnd :: restE⟩ sE wE
        ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) :
    (let argvR : Array Value := #[.ref evmRef, .ref (.cell addrCid []), .int gas,
        .ref (.cell weiCid weiPath), .ref (.cell slCid []), .ref (.cell bufCid [])]
     (ExitsWith P (specHost regionLen creations) I rawN argvR #[]
        ({ fr8 with work := [], pending := some ⟨.define n9, #[]⟩ } :: rest) sSl w2 .static →
      ∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr8 :: rest⟩ sSl w2 m s' w' ∧
        StepExits P (specHost regionLen creations) I m s' w' .static) ∧
     (∀ (z rds : Nat) (sAfter : InterpState) (w' : World)
        (_ : sAfter.cells[bufCid]? = some (some (.agg #[.ptr e1Addr, .int 0, .int 0]))),
      ReturnsTo P (specHost regionLen creations) I rawN argvR #[]
        ({ fr8 with work := [], pending := some ⟨.define n9, #[]⟩ } :: rest) sSl w2
        (.agg #[.bool (decide ((z : Int) != 0)), .int rds]) sAfter w' →
      ∃ frR : Frame,
        Steps P (specHost regionLen creations) I ⟨fr8 :: rest⟩ sSl w2 ⟨frR :: rest⟩ sAfter w' ∧
        AtReturn frR (.agg #[.bool (decide ((z : Int) != 0)), .int rds]))) := by
  intro argvR
  have hargsR : (argsR.mapM (fun o => fr8.value o.value) : InterpM Fe.EVM.Env World (Array Value)) = pure argvR := by
    unfold callArgsIs argVals at hcallR
    simp only [Bool.and_eq_true, beq_iff_eq] at hcallR
    have hL := hcallR.2
    generalize hAL : argsR.toList = al at hL
    cases al with
    | nil => simp at hL
    | cons a0 t1 =>
      cases t1 with
      | nil => simp at hL
      | cons a1 t2 =>
        cases t2 with
        | nil => simp at hL
        | cons a2 t3 =>
          cases t3 with
          | nil => simp at hL
          | cons a3 t4 =>
            cases t4 with
            | nil => simp at hL
            | cons a4 t5 =>
              cases t5 with
              | nil => simp at hL
              | cons a5 t6 =>
                cases t6 with
                | cons _ _ => simp at hL
                | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hL
                  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩ := hL
                  rw [Array.mapM_eq_mapM_toList, hAL]
                  simp [Frame.value, ha0, ha1, ha2, ha3, ha4, ha5,
                    h8_0, h8_7, h8_1, h8_2, h8_8, h8_6, argvR]
  have hblk8 : fr8.body.blocks[fr8.block]? = some blk := by rw [h8_b, h8_blk]; exact hblk
  have hat8 : AtStmt fr8 blk ⟨sid8, .define n9 (.call csR rawN argsR #[])⟩ :=
    AtStmt.mk (fr := fr8) (h8_b ▸ hnf) hblk8 (by rw [h8_st]; exact h8) h8_w
  constructor
  · intro hex
    exact Events.steps_call_body_exit hat8 hargsR hrawBody hex
  · intro z rds sAfter w' hbfAfter hretR
    let resVal : Value := .agg #[.bool (decide ((z : Int) != 0)), .int rds]
    have hs8 := steps_call_body_define (P := P) (host := specHost regionLen creations) (I := I)
      hat8 hargsR hrawBody (by rw [h8_sz]; exact hn9) h8_pn hretR (rest := rest)
    let fr9 : Frame := (fr8.setVal n9 resVal).succ
    have hs9 := step_end_nonMatching (P := P) (host := specHost regionLen creations) (I := I)
      (suspended := suspended) (sAcc := n5)
      (AtStmt.mk (fr := fr9) (by simp [fr9, Frame.succ, h8_b]; exact hnf)
        (by simp [fr9, Frame.succ, h8_b, h8_blk]; exact hblk)
        (by simp [fr9, Frame.succ, h8_st]; exact h9) rfl)
      (by simp [fr9, Frame.succ, h8_ss]) hne56 (by simp [fr9, Frame.succ, h8_br])
      (rest := rest) (s := sAfter) (w := w')
    let fr10 : Frame := fr9.succ
    have hs10 := Events.steps_end_session (P := P) (host := specHost regionLen creations) (I := I)
      (AtStmt.mk (fr := fr10) (by simp [fr10, fr9, Frame.succ, h8_b]; exact hnf)
        (by simp [fr10, fr9, Frame.succ, h8_b, h8_blk]; exact hblk)
        (by simp [fr10, fr9, Frame.succ, h8_st]; exact h10) rfl)
      (by simp [fr10, fr9, Frame.succ, h8_ss])
      (hResume { fr10 with sessions := #[], pending := some ⟨.slide, #[]⟩ } sAfter w' rest rfl
        (by simp [fr10, fr9, Frame.succ, h8_b]; exact hnf)
        ⟨blk, ⟨sid10, .«end» n5⟩, by simp [fr10, fr9, Frame.succ, h8_b, h8_blk]; exact hblk,
          by simp [fr10, fr9, Frame.succ, h8_st]; exact h10⟩)
    let fr11 : Frame := { fr10 with sessions := #[], pending := none, work := [] }.succ
    have hdropBody : (nBodyOf P dropN).isSome = true := by
      cases hdb : nBodyOf P dropN with
      | none =>
        unfold memBufferDropZeroNOk at hdropZeroOk
        unfold nBodyOf at hdb
        cases hfnD : P.funcs[dropN]? with
        | none => simp [hfnD] at hdropZeroOk
        | some fnD =>
          rw [hfnD] at hdropZeroOk hdb
          cases hfkD : fnD.kind <;> simp [hfkD] at hdropZeroOk hdb
      | some _ => rfl
    have hs11 := steps_drop_root_call (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (AtStmt.mk (fr := fr11) (by simp [fr11, fr10, fr9, Frame.succ, h8_b]; exact hnf)
        (by simp [fr11, fr10, fr9, Frame.succ, h8_b, h8_blk]; exact hblk)
        (by simp [fr11, fr10, fr9, Frame.succ, h8_st]; exact h11) rfl)
      (ridx := 1) (c := bufCid) (val := .agg #[.ptr e1Addr, .int 0, .int 0]) (gDrop := dropN) (ti := tiD1)
      (rt := rt1) (name := nm1)
      (by simp [fr11, fr10, fr9, Frame.succ, h8_b]; exact hdrop1)
      (by simp [fr11, fr10, fr9, Frame.succ, h8_b, hroots]) hrt1k
      (by
        have hrt9 : fr9.roots = #[some (.cell addrCid []), some (.cell bufCid [])] := by
          dsimp only [fr9, Frame.succ]; exact setVal_roots_eq (by rw [h8_b]; exact hroots) hrt0k hrt1k h8_rt
        show fr9.roots[1]? = some (some (.cell bufCid []))
        rw [hrt9]; rfl)
      htiD1 hglD1 hdiD1 hbfAfter rfl hdropBody
      (fun r' => memBufferDropZeroN_sound (regionLen := regionLen) (creations := creations)
        (addr := e1Addr) (len := 0) (rest := r') hdropZeroOk)
      (rest := rest) (s := sAfter) (w := w')
    let fr12 : Frame := fr11.succ
    have hret12 : AtReturn fr12 resVal :=
      atReturn_of (by simp [fr12, fr11, fr10, fr9, Frame.succ, h8_b]; exact hnf)
        (by simp [fr12, fr11, fr10, fr9, Frame.succ, h8_b, h8_blk]; exact hblk)
        (by simp [fr12, fr11, fr10, fr9, Frame.succ, h8_st]; exact Array.getElem?_eq_none_iff.mp h12) htm rfl
        (by simp [fr12, fr11, fr10, fr9, Frame.succ])
        (by simp [fr12, fr11, fr10, fr9, Frame.succ, h8_br])
        (by dsimp only [RetVal, fr12, fr11, fr10, fr9, Frame.succ]; rw [hnret]; exact Fe.Link2.setVal_env_self (by rw [h8_sz]; exact hn9))
    exact ⟨fr12, hs8.trans (.step hs9 (hs10.trans hs11)), hret12⟩

private theorem execBlocks_step_sv {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {prev : Option Nat} {bid : Nat} {blk : HBlock} {st : Fe.Sonatina.H.State} {o : FOut}
    (hb : f.block? bid = some blk) (hph : blk.phis = [])
    (h : ExecBlocks S I f env prev bid st o) :
    ∃ bo, ExecBody S I env blk.body st bo ∧
      ((∃ env' st' nxt, bo = .cont env' st' ∧ stepTerm I env' st' blk.term = .goto nxt ∧
          ExecBlocks S I f env' (some bid) nxt st' o) ∨
       (∃ env' st' vs, bo = .cont env' st' ∧ stepTerm I env' st' blk.term = .ret vs ∧ o = .ret vs st') ∨
       (∃ env' st' out, bo = .cont env' st' ∧ stepTerm I env' st' blk.term = .halt out ∧ o = .halt out) ∨
       (∃ out, bo = .halt out ∧ o = .halt out)) := by
  cases h with
  | goto hb' hphi hbd htm hnext =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    exact ⟨_, hbd, .inl ⟨_, _, _, rfl, htm, hnext⟩⟩
  | ret hb' hphi hbd htm =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    exact ⟨_, hbd, .inr (.inl ⟨_, _, _, rfl, htm, rfl⟩)⟩
  | halt hb' hphi hbd htm =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    exact ⟨_, hbd, .inr (.inr (.inl ⟨_, _, _, rfl, htm, rfl⟩))⟩
  | bodyHalt hb' hphi hbd =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    exact ⟨_, hbd, .inr (.inr (.inr ⟨_, rfl, rfl⟩))⟩

private theorem execBlocks_jump_cont {S : HSection} {I : ExecutionEnv} {f : HFunc}
    {env env' : HEnv} {prev : Option Nat} {bid nxt : Nat} {blk : HBlock}
    {st st' : Fe.Sonatina.H.State} {o : FOut}
    (hb : f.block? bid = some blk) (hph : blk.phis = [])
    (htm : blk.term = .base (.jump nxt))
    (h : ExecBlocks S I f env prev bid st o)
    (hdet : ∀ bo, ExecBody S I env blk.body st bo → bo = .cont env' st') :
    ExecBlocks S I f env' (some bid) nxt st' o := by
  cases h with
  | goto hb' hphi hbd ht hnext =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    have heq := hdet _ hbd; injection heq with hE hS
    rw [htm] at ht; simp [stepTerm] at ht; subst ht
    rw [← hE, ← hS]; exact hnext
  | ret hb' hphi hbd ht =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    rw [htm] at ht; simp [stepTerm] at ht
  | halt hb' hphi hbd ht =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    rw [htm] at ht; simp [stepTerm] at ht
  | bodyHalt hb' hphi hbd =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    cases hdet _ hbd

private theorem execBlocks_ret_var_sv {S : HSection} {I : ExecutionEnv} {f : HFunc}
    {env : HEnv} {prev : Option Nat} {bid v : Nat} {blk : HBlock}
    {st : Fe.Sonatina.H.State} {val : Fe.Sonatina.H.Val} {o : FOut}
    (hb : f.block? bid = some blk) (hph : blk.phis = []) (hbd : blk.body = [])
    (htm : blk.term = .base (.ret [.var v]))
    (hv : env[v]? = some val)
    (h : ExecBlocks S I f env prev bid st o) :
    o = .ret [val] st := by
  cases h with
  | goto hb' hphi hbody ht _ =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    rw [hbd] at hbody; cases hbody
    rw [htm] at ht; simp [stepTerm, evalOp, hv] at ht
  | ret hb' hphi hbody ht =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    rw [hbd] at hbody; cases hbody
    rw [htm] at ht; simp [stepTerm, evalOp, hv] at ht; cases ht; rfl
  | halt hb' hphi hbody ht =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    rw [hbd] at hbody; cases hbody
    rw [htm] at ht; simp [stepTerm, evalOp, hv] at ht
  | bodyHalt hb' hphi hbody =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    rw [hbd] at hbody; cases hbody

private theorem execBlocks_call1_jump_sv {S : HSection} {I : ExecutionEnv} {f : HFunc}
    {env : HEnv} {prev : Option Nat} {bid nxt v : Nat} {ty : Fe.Sonatina.Ty}
    {callee : String} {ops : List Fe.Sonatina.Operand} {vs : List Fe.Sonatina.H.Val}
    {blk : HBlock} {st : Fe.Sonatina.H.State} {o : FOut}
    (hb : f.block? bid = some blk) (hph : blk.phis = [])
    (hbd : blk.body = [⟨[(v, ty)], .base (.call callee ops)⟩])
    (htm : blk.term = .base (.jump nxt))
    (hargs : ops.mapM (evalOp env) = some vs)
    (h : ExecBlocks S I f env prev bid st o) :
    (∃ val st', ExecFunc S I callee vs st (.ret [val] st') ∧
      ExecBlocks S I f (env.insert v val) (some bid) nxt st' o) ∨
    (∃ out, ExecFunc S I callee vs st (.halt out) ∧ o = .halt out) := by
  cases h with
  | goto hb' hphi hbody ht hnext =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    rw [hbd] at hbody
    rcases hbody_call_step hbody hargs with ⟨vals, st', env1, hcall, hbv, hrest⟩ | ⟨out, _, hcontra⟩
    · cases vals with
      | nil => simp [bindVals] at hbv
      | cons val restV =>
        cases restV with
        | cons _ _ => simp [bindVals] at hbv
        | nil =>
          have henv1 := bindVals_one_insert hbv
          have hnil := hbody_nil hrest
          injection hnil with hE hS
          rw [hE, henv1, hS] at hnext
          rw [htm] at ht; simp [stepTerm] at ht; subst ht
          exact .inl ⟨val, st', hcall, hnext⟩
    · cases hcontra
  | ret hb' hphi hbody ht =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    rw [htm] at ht; simp [stepTerm] at ht
  | halt hb' hphi hbody ht =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    rw [htm] at ht; simp [stepTerm] at ht
  | bodyHalt hb' hphi hbody =>
    rw [hb] at hb'; cases hb'
    simp [Fe.Sonatina.H.enter, hph] at hphi; cases hphi
    rw [hbd] at hbody
    rcases hbody_call_step hbody hargs with ⟨_, _, _, _, _, hrest⟩ | ⟨out, hcall, hEq⟩
    · cases hbody_nil hrest
    · exact .inr ⟨out, hcall, by cases hEq; rfl⟩

/-- U-side blocks `b0` + `b1` of `send_value`: allocate `bufBlk` (96) and `slBlk` (64),
    call `emptyU` (`memBufEmpty_sound`), and `objStore` into `bufBlk`. -/
private theorem sendValueU_b0b1 {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {b0 b1 : HBlock} {id1 id3 : Nat}
    {a0 a1 a2 v3 v4 v5 : Nat} {bufS sliceS emptyU : String} {emptyN : FuncId}
    {addr gas wei : Nat} {G : W} {sE : InterpState} {w : World}
    {hs : Fe.Sonatina.H.State} {o : FOut} {rEmpty : List Frame}
    (hb0 : f.block? b0.id = some b0) (hph0 : b0.phis = [])
    (hbd0 : b0.body = [⟨[(v3, .objRef (.struct bufS))], .objAlloc (.struct bufS)⟩,
                       ⟨[(v4, .objRef (.struct sliceS))], .objAlloc (.struct sliceS)⟩])
    (ht0 : b0.term = .base (.jump id1))
    (hb1 : f.block? id1 = some b1) (hph1 : b1.phis = [])
    (hbd1 : b1.body = [⟨[(v5, .struct bufS)], .base (.call emptyU [])⟩,
                       ⟨[], .objStore (.struct bufS) (.var v3) (.var v5)⟩])
    (ht1 : b1.term = .base (.jump id3))
    (hbufS : isBufStruct S.module bufS = true) (hslS : isSliceStruct S.module sliceS = true)
    (hnd : [a0, a1, a2, v3, v4, v5].Nodup)
    (hemptyOk : memBufEmptyOk P S.module emptyU emptyN = true)
    (hrel : StRel G sE w hs) (hbud : hs.heapReq < heapBudget)
    (hrun : ExecBlocks S I f
      (((({} : HEnv).insert a0 (.agg [.int 256 addr])).insert a1 (.int 256 gas)).insert a2 (.agg [.int 256 wei]))
      none b0.id hs o) :
    let bufBlk := hs.blocks.size
    let slBlk := hs.blocks.size + 1
    let env0 : HEnv := (((({} : HEnv).insert a0 (.agg [.int 256 addr])).insert a1 (.int 256 gas)).insert a2 (.agg [.int 256 wei]))
    let envB1 : HEnv := ((env0.insert v3 (.ptr bufBlk 0)).insert v4 (.ptr slBlk 0))
    ∃ (G1 : W) (w1 : World) (st3 : Fe.Sonatina.H.State) (e1 : HeapEntry),
      G ≤ G1 ∧ G1 = { G with heap := e1 :: G.heap, spent := G.spent } ∧
      e1.block = hs.blocks.size + 2 ∧
      st3.heapReq = hs.heapReq ∧
      hs.blocks.size + 2 < st3.blocks.size ∧
      ObjBlock st3 bufBlk 96 ∧
      st3.cellsAt bufBlk 0 32 = (Fe.Sonatina.H.Val.ptr e1.block 0).cells ∧
      st3.cellsAt bufBlk 64 32 = (Fe.Sonatina.H.Val.int 256 0).cells ∧
      (st3.cellsAt bufBlk 0 32).all MByte.written = true ∧
      (st3.cellsAt bufBlk 64 32).all MByte.written = true ∧
      ObjBlock st3 slBlk 64 ∧
      (∀ e ∈ G1.objs, e.block ≠ bufBlk ∧ e.block ≠ slBlk) ∧
      (∀ e ∈ G1.heap, e.block ≠ bufBlk ∧ e.block ≠ slBlk) ∧
      (∀ lo hi, (bufBlk, lo, hi) ∉ G1.written ∧ (slBlk, lo, hi) ∉ G1.written) ∧
      StRel G1 sE w1 st3 ∧
      ReturnsTo P (specHost regionLen creations) I emptyN #[] #[] rEmpty sE w
        (.agg #[.ptr e1.addr, .int 0, .int 0]) sE w1 ∧
      ExecBlocks S I f (envB1.insert v5 (.agg [.ptr e1.block 0, .int 256 0, .int 256 0])) (some id1) id3 st3 o := by
  intro bufBlk slBlk env0 envB1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hbufLk : S.module.structs.lookup bufS = some [.int 256, .int 256, .int 256] := by
    unfold isBufStruct at hbufS; exact beq_iff_eq.mp hbufS
  have hslLk : S.module.structs.lookup sliceS = some [.int 256, .int 256] := by
    unfold isSliceStruct at hslS; exact beq_iff_eq.mp hslS
  have hszBuf : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel (.struct bufS) = some 96 := by
    simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hbufLk]
  have hszSl : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel (.struct sliceS) = some 64 := by
    simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hslLk]
  have hhTypeBuf : Fe.Sonatina.H.Ty.hType S.module.structs Fe.Sonatina.H.sizeFuel (.struct bufS) = true := by
    simp [Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, hbufLk, Fe.Sonatina.H.widths]
  obtain ⟨bo0, hbo0, hrest0⟩ := execBlocks_step_sv hb0 hph0 hrun
  rw [hbd0] at hbo0
  obtain ⟨addrB, freshB, env0a, haB, hfB, hbv3, hbo0a⟩ := hbody_objAlloc_step_sv hbo0 hszBuf
  have henv0a := bindVals_one_insert hbv3; subst henv0a
  let st0a := hs.allocObj 96 addrB freshB
  have hst0aSz : st0a.blocks.size = hs.blocks.size + 1 := by simp [st0a, Fe.Sonatina.H.State.allocObj]
  obtain ⟨addrS, freshS, env0b, haS, hfS, hbv4, hbo0b⟩ := hbody_objAlloc_step_sv hbo0a hszSl
  rw [hst0aSz] at hbv4
  have henv0b := bindVals_one_insert hbv4; subst henv0b
  have hbo0Eq := hbody_nil hbo0b; subst hbo0Eq
  let st1 := st0a.allocObj 64 addrS freshS
  have hblks1 : ExecBlocks S I f envB1 (some b0.id) id1 st1 o := by
    rcases hrest0 with ⟨_, _, _, hcont, ht', hnext⟩ | ⟨_, _, _, _, ht', _⟩ | ⟨_, _, _, _, ht', _⟩ | ⟨_, hcontra, _⟩
    · injection hcont with hE hS; subst hE; subst hS
      rw [ht0] at ht'; simp [stepTerm] at ht'; subst ht'; exact hnext
    · rw [ht0] at ht'; simp [stepTerm] at ht'
    · rw [ht0] at ht'; simp [stepTerm] at ht'
    · cases hcontra
  have hst1Sz : st1.blocks.size = hs.blocks.size + 2 := by simp [st1, st0a, Fe.Sonatina.H.State.allocObj]
  have hrel1 : StRel G sE w st1 := by
    have hrel0a : StRel G sE w st0a :=
      StRel.keepBlocks hrel rfl rfl (by simp [st0a, Fe.Sonatina.H.State.allocObj])
        (fun b hb => by simp [st0a, Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hb])
    exact StRel.keepBlocks hrel0a rfl rfl (by simp [st1, Fe.Sonatina.H.State.allocObj])
      (fun b hb => by simp [st1, Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hb])
  have hobjBuf1 : ObjBlock st1 bufBlk 96 := by
    refine ⟨{ kind := .obj, size := 96, addr := addrB, bytes := (freshB.map MByte.unw).toArray }, ?_, rfl, rfl, by simp [hfB], by decide⟩
    have h1 : st1.blocks[bufBlk]? = st0a.blocks[bufBlk]? := by
      have hlt : bufBlk < st0a.blocks.size := by rw [hst0aSz]; omega
      show (st0a.blocks.push _)[bufBlk]? = st0a.blocks[bufBlk]?
      rw [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt]
    have h2 : st0a.blocks[bufBlk]? = some { kind := .obj, size := 96, addr := addrB, bytes := (freshB.map MByte.unw).toArray } :=
      Array.getElem?_push_size
    exact h1.trans h2
  have hobjSl1 : ObjBlock st1 slBlk 64 := by
    refine ⟨{ kind := .obj, size := 64, addr := addrS, bytes := (freshS.map MByte.unw).toArray }, ?_, rfl, rfl, by simp [hfS], by decide⟩
    have hsz0 : slBlk = st0a.blocks.size := hst0aSz.symm
    show (st0a.blocks.push _)[slBlk]? = _
    rw [hsz0]; exact Array.getElem?_push_size
  obtain ⟨bo1, hbo1, hrest1⟩ := execBlocks_step_sv hb1 hph1 hblks1
  rw [hbd1] at hbo1
  rcases hbody_call_step hbo1 (by rfl) with ⟨valsE, st2, env1a, hcallE, hbv5, hbo1a⟩ | ⟨outE, hcallE, _⟩
  · obtain ⟨G1, w1, st2', e1, hGle1, hG1eq, hkeep2, _, _, he1blk, hreq2, hoE, hretE, hrel2⟩ :=
      memBufEmpty_sound (regionLen := regionLen) (creations := creations) (rest := rEmpty)
        hemptyOk hrel1 (by simpa [st1, st0a, Fe.Sonatina.H.State.allocObj] using hbud) hcallE
    cases hoE
    have henv1a := bindVals_one_insert hbv5; subst henv1a
    have hst2Sz : hs.blocks.size + 2 < st2.blocks.size := by
      obtain ⟨mb, hmb, _, _⟩ := hrel2.heap.block e1 (by rw [hG1eq]; exact List.mem_cons_self)
      have := (Array.getElem?_eq_some_iff.mp hmb).1
      rw [he1blk, hst1Sz] at this; exact this
    have hobjBuf2 : ObjBlock st2 bufBlk 96 := by
      obtain ⟨mb, hmb, hk, hsz, hby, h32⟩ := hobjBuf1
      exact ⟨mb, (hkeep2 bufBlk (by omega)).trans hmb, hk, hsz, hby, h32⟩
    have hobjSl2 : ObjBlock st2 slBlk 64 := by
      obtain ⟨mb, hmb, hk, hsz, hby, h32⟩ := hobjSl1
      exact ⟨mb, (hkeep2 slBlk (by omega)).trans hmb, hk, hsz, hby, h32⟩
    let vBufAgg : Fe.Sonatina.H.Val := .agg [.ptr st1.blocks.size 0, .int 256 0, .int 256 0]
    let st3 := st2.write (.at bufBlk 0) vBufAgg.cells
    have hv3_1a : (envB1.insert v5 vBufAgg)[v3]? = some (.ptr bufBlk 0) := by
      dsimp only [envB1]
      rw [env_insert_ne (Ne.symm hnd.2.2.2.1.2.1), env_insert_ne (Ne.symm hnd.2.2.2.1.1)]; simp
    have hv5_1a : (envB1.insert v5 vBufAgg)[v5]? = some vBufAgg := by simp
    have hfitsBuf : Fe.Sonatina.H.Val.fitsIn S.module.structs vBufAgg (.struct bufS) = true := by
      simp [vBufAgg, Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.Ty.fieldTys, hbufLk]
    have hrangeBuf : st2.range (.ptr bufBlk 0) 96 = some (.at bufBlk 0) := by
      obtain ⟨mb, hmb, _, hsz, _, _⟩ := hobjBuf2
      simp [Fe.Sonatina.H.State.range, hmb, hsz]
    have hos1 : stepInst S.ctx I (envB1.insert v5 vBufAgg) st2 (.objStore (.struct bufS) (.var v3) (.var v5)) = .ok [] st3 := by
      simp only [stepInst, evalOp, hv3_1a, hv5_1a, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
        Fe.Sonatina.H.HSection.ctx, hhTypeBuf, hfitsBuf, Bool.and_self, hszBuf, hrangeBuf, st3, vBufAgg]
    obtain ⟨env1b, hbvOS, hbo1b⟩ := hbody_inst_ok hbo1a hos1
    cases hbvOS
    have hbo1Eq := hbody_nil hbo1b; subst hbo1Eq
    have hblks3 : ExecBlocks S I f (envB1.insert v5 vBufAgg) (some id1) id3 st3 o := by
      rcases hrest1 with ⟨_, _, _, hcont, ht', hnext⟩ | ⟨_, _, _, _, ht', _⟩ | ⟨_, _, _, _, ht', _⟩ | ⟨_, hcontra, _⟩
      · injection hcont with hE hS; subst hE; subst hS
        rw [ht1] at ht'; simp [stepTerm] at ht'; subst ht'; exact hnext
      · rw [ht1] at ht'; simp [stepTerm] at ht'
      · rw [ht1] at ht'; simp [stepTerm] at ht'
      · cases hcontra
    have hdisjObj : ∀ e ∈ G1.objs, e.block ≠ bufBlk ∧ e.block ≠ slBlk := by
      intro e he
      rw [hG1eq] at he
      obtain ⟨_, _, mb, hmb, _⟩ := hrel.objs.block e he
      have hlt := (Array.getElem?_eq_some_iff.mp hmb).1
      exact ⟨by omega, by omega⟩
    have hdisjHeap : ∀ e ∈ G1.heap, e.block ≠ bufBlk ∧ e.block ≠ slBlk := by
      intro e he
      rw [hG1eq] at he
      rcases List.mem_cons.mp he with rfl | he0
      · rw [he1blk, hst1Sz]; exact ⟨by omega, by omega⟩
      · obtain ⟨mb, hmb, _, _⟩ := hrel.heap.block e he0
        have hlt := (Array.getElem?_eq_some_iff.mp hmb).1
        exact ⟨by omega, by omega⟩
    have hdisjWr : ∀ lo hi, (bufBlk, lo, hi) ∉ G1.written ∧ (slBlk, lo, hi) ∉ G1.written := by
      intro lo hi
      rw [hG1eq]
      exact ⟨fun hm => by have := hrel.writtenLt bufBlk lo hi hm; omega,
             fun hm => by have := hrel.writtenLt slBlk lo hi hm; omega⟩
    have hrel3 : StRel G1 sE w1 st3 :=
      StRel.writeUnrelated hrel2 (fun e he => (hdisjObj e he).1)
        (fun e he => (hdisjHeap e he).1) (fun b' lo hi hm heq => (hdisjWr lo hi).1 (heq ▸ hm))
    obtain ⟨hobjBuf3, hbfC0, hbfC2, hbfWr0, hbfWr2⟩ := tempBuf_store_cells (b := st1.blocks.size) hobjBuf2
    have hobjSl3 : ObjBlock st3 slBlk 64 := by
      obtain ⟨mb, hmb, hk, hsz, hby, h32⟩ := hobjSl2
      have hne : slBlk ≠ bufBlk := by omega
      have heq : st3.blocks[slBlk]? = st2.blocks[slBlk]? := by
        dsimp only [st3]; rw [Fe.Sonatina.H.write_blocks_get?, hmb]; simp [hne]
      exact ⟨mb, heq.trans hmb, hk, hsz, hby, h32⟩
    refine ⟨G1, w1, st3, e1, hGle1, hG1eq, he1blk.trans hst1Sz,
      by dsimp only [st3, Fe.Sonatina.H.State.write]; rw [hreq2]; rfl,
      by simpa [st3, Fe.Sonatina.H.write_blocks_size] using hst2Sz,
      hobjBuf3, by simpa [he1blk] using hbfC0, hbfC2, hbfWr0, hbfWr2, hobjSl3,
      hdisjObj, hdisjHeap, hdisjWr, hrel3, hretE, by simpa [he1blk, vBufAgg] using hblks3⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hoE, _, _⟩ :=
      memBufEmpty_sound (regionLen := regionLen) (creations := creations) (rest := [])
        hemptyOk hrel1 (by simpa [st1, st0a, Fe.Sonatina.H.State.allocObj] using hbud) hcallE
    cases hoE

/-- U-side blocks `b3` + `b5` + `followEmptyJumps` to `b2` of `send_value`:
    call `allocU 0` + `castU` (`memSliceEmpty_sound`), `aggMake`, `objStore slBlk`, and reach `b2`. -/
private theorem sendValueU_b3b5 {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {b3 b5 b2 : HBlock} {id1 id3 id5 id4 : Nat}
    {a0 a1 a2 v3 v4 v5 v12 v13 v17 : Nat} {sliceS allocU castU : String} {sliceEmptyN : FuncId}
    {addr gas wei bufBlk slBlk e1Blk : Nat}
    {G1 : W} {sB : InterpState} {w1 : World} {st3 : Fe.Sonatina.H.State} {o : FOut}
    {caller : Frame} {resV : ValueId} {rest : List Frame}
    (hb3 : f.block? id3 = some b3) (hph3 : b3.phis = [])
    (hbd3 : b3.body = [⟨[(v12, .int 256)], .base (.call allocU [.imm 256 0])⟩,
                       ⟨[(v13, .int 256)], .base (.call castU [.var v12])⟩])
    (ht3 : b3.term = .base (.jump id5))
    (hb5 : f.block? id5 = some b5) (hph5 : b5.phis = [])
    (hbd5 : b5.body = [⟨[(v17, .struct sliceS)], .aggMake (.struct sliceS) [.op (.var v13), .op (.imm 256 0)]⟩,
                       ⟨[], .objStore (.struct sliceS) (.var v4) (.var v17)⟩])
    (ht5 : b5.term = .base (.jump id4))
    (hfol2 : followEmptyJumps f 2 id4 = some b2)
    (hslS : isSliceStruct S.module sliceS = true)
    (hnd : [a0, a1, a2, v3, v4, v5, v12, v13, v17].Nodup)
    (hsliceOk : memSliceEmptyNOk P S.module allocU castU sliceEmptyN = true)
    (hrelB : StRel G1 sB w1 st3) (hbud : st3.heapReq < heapBudget)
    (hneBS : bufBlk ≠ slBlk) (hbfLt : bufBlk < st3.blocks.size) (hslLt : slBlk < st3.blocks.size)
    (hobjBuf3 : ObjBlock st3 bufBlk 96)
    (hbfC0 : st3.cellsAt bufBlk 0 32 = (Fe.Sonatina.H.Val.ptr e1Blk 0).cells)
    (hbfC2 : st3.cellsAt bufBlk 64 32 = (Fe.Sonatina.H.Val.int 256 0).cells)
    (hbfWr0 : (st3.cellsAt bufBlk 0 32).all MByte.written = true)
    (hbfWr2 : (st3.cellsAt bufBlk 64 32).all MByte.written = true)
    (hobjSl3 : ObjBlock st3 slBlk 64)
    (hdisjObj : ∀ e ∈ G1.objs, e.block ≠ bufBlk ∧ e.block ≠ slBlk)
    (hdisjHeap : ∀ e ∈ G1.heap, e.block ≠ bufBlk ∧ e.block ≠ slBlk)
    (hdisjWr : ∀ lo hi, (bufBlk, lo, hi) ∉ G1.written ∧ (slBlk, lo, hi) ∉ G1.written)
    (hpend : caller.pending = some ⟨.define resV, #[]⟩)
    (hnoSess : caller.sessions.any (·.1 == resV) = false)
    (hresV : resV < caller.env.size)
    (hflC : NoFlags caller.body)
    (hblkC : ∃ blk st, caller.body.blocks[caller.block]? = some blk ∧ blk.statements[caller.stmt]? = some st)
    (hblks3 : ExecBlocks S I f
      ((((((({} : HEnv).insert a0 (.agg [.int 256 addr])).insert a1 (.int 256 gas)).insert a2 (.agg [.int 256 wei])).insert
        v3 (.ptr bufBlk 0)).insert v4 (.ptr slBlk 0)).insert v5 (.agg [.ptr e1Blk 0, .int 256 0, .int 256 0]))
      (some id1) id3 st3 o) :
    let envIn : HEnv :=
      ((((((({} : HEnv).insert a0 (.agg [.int 256 addr])).insert a1 (.int 256 gas)).insert a2 (.agg [.int 256 wei])).insert
        v3 (.ptr bufBlk 0)).insert v4 (.ptr slBlk 0)).insert v5 (.agg [.ptr e1Blk 0, .int 256 0, .int 256 0]))
    ∃ (G2 : W) (w2 : World) (st5 : Fe.Sonatina.H.State) (e2 : HeapEntry) (rtSl : RootInfo) (suspended : Frame) (prev2 : Option Nat),
      G1 ≤ G2 ∧ G2 = { G1 with heap := e2 :: G1.heap, spent := G1.spent } ∧
      ObjBlock st5 bufBlk 96 ∧
      (st5.cellsAt bufBlk 0 32).all MByte.written = true ∧
      st5.load bufBlk 0 (.int 256) = some (.ptr e1Blk 0) ∧
      (st5.cellsAt bufBlk 64 32).all MByte.written = true ∧
      st5.load bufBlk 64 (.int 256) = some (.int 256 0) ∧
      ObjBlock st5 slBlk 64 ∧
      (st5.cellsAt slBlk 0 32).all MByte.written = true ∧
      st5.load slBlk 0 (.int 256) = some (.ptr e2.block 0) ∧
      (st5.cellsAt slBlk 32 32).all MByte.written = true ∧
      st5.load slBlk 32 (.int 256) = some (.int 256 0) ∧
      (∀ e ∈ G2.objs, e.block ≠ bufBlk) ∧
      (∀ e ∈ G2.heap, e.block ≠ bufBlk) ∧
      (∀ lo hi, (bufBlk, lo, hi) ∉ G2.written) ∧
      (let sSl : InterpState := { sB with cells := sB.cells.push (some (.agg #[.ptr e2.addr, .int 0])), tys := sB.tys.push rtSl.ty }
       let caller' : Frame := ({ caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }.setVal resV (.ref (.cell sB.cells.size []))).succ
       (∃ frSE, EnterOk P (specHost regionLen creations) I sliceEmptyN #[] #[] sB w1 frSE sB w1 ∧
         Steps P (specHost regionLen creations) I ⟨frSE :: caller :: rest⟩ sB w1 ⟨caller' :: rest⟩ sSl w2) ∧
       (∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
         cEnd.pending = some ⟨.slide, #[]⟩ →
         NoFlags cEnd.body →
         (∃ blk' st', cEnd.body.blocks[cEnd.block]? = some blk' ∧ blk'.statements[cEnd.stmt]? = some st') →
         Steps P (specHost regionLen creations) I ⟨suspended :: cEnd :: restE⟩ sE wE
           ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) ∧
       StRel G2 sSl w2 st5) ∧
      ExecBlocks S I f
        (((envIn.insert v12 (.ptr e2.block 0)).insert v13 (.ptr e2.block 0)).insert v17 (.agg [.ptr e2.block 0, .int 256 0]))
        prev2 b2.id st5 o := by
  intro envIn
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hslLk : S.module.structs.lookup sliceS = some [.int 256, .int 256] := by
    unfold isSliceStruct at hslS; exact beq_iff_eq.mp hslS
  have hszSl : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel (.struct sliceS) = some 64 := by
    simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hslLk]
  have hhTypeSl : Fe.Sonatina.H.Ty.hType S.module.structs Fe.Sonatina.H.sizeFuel (.struct sliceS) = true := by
    simp [Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, hslLk, Fe.Sonatina.H.widths]
  obtain ⟨bo3, hbo3, hrest3⟩ := execBlocks_step_sv hb3 hph3 hblks3
  rw [hbd3] at hbo3
  have hargA : ([Fe.Sonatina.Operand.imm 256 0]).mapM (evalOp envIn) = some [.int 256 0] := rfl
  rcases hbody_call_step hbo3 hargA with ⟨valsA, st4, env3a, hcallA, hbv12, hbo3a⟩ | ⟨outA, hcallA, _⟩
  · obtain ⟨G2, w2, st4', e2, rtSl, suspended, hGle2, hG2eq, hkeep4, _, _, he2blk, _, hoA, _, hYield, hResume, hrel4⟩ :=
      memSliceEmpty_sound (regionLen := regionLen) (creations := creations) (rest := rest) (oC := .halt (.ends (.error .static)))
        hsliceOk hrelB hbud hpend hnoSess hresV hflC hblkC hcallA
    cases hoA
    have henv3a := bindVals_one_insert hbv12; subst henv3a
    have hv12_3a : (envIn.insert v12 (.ptr st3.blocks.size 0))[v12]? = some (.ptr st3.blocks.size 0) := by simp
    have hargC : ([Fe.Sonatina.Operand.var v12]).mapM (evalOp (envIn.insert v12 (.ptr st3.blocks.size 0))) = some [.ptr st3.blocks.size 0] := by
      simp only [List.mapM_cons, List.mapM_nil, evalOp, hv12_3a]; rfl
    rcases hbody_call_step hbo3a hargC with ⟨valsC, st4c, env3b, hcallC, hbv13, hbo3b⟩ | ⟨outC, hcallC, _⟩
    · have hoC : FOut.ret valsC st4c = .ret [.ptr st3.blocks.size 0] st4 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hoA2, hcs, _⟩ :=
          memSliceEmpty_sound (regionLen := regionLen) (creations := creations) (rest := rest) (oC := .ret valsC st4c)
            hsliceOk hrelB hbud hpend hnoSess hresV hflC hblkC hcallA
        cases hoA2; exact hcs hcallC
      cases hoC
      have henv3b := bindVals_one_insert hbv13; subst henv3b
      have hbo3Eq := hbody_nil hbo3b; subst hbo3Eq
      let env3 : HEnv := (envIn.insert v12 (.ptr st3.blocks.size 0)).insert v13 (.ptr st3.blocks.size 0)
      have hblks5 : ExecBlocks S I f env3 (some id3) id5 st4 o := by
        rcases hrest3 with ⟨_, _, _, hcont, ht', hnext⟩ | ⟨_, _, _, _, ht', _⟩ | ⟨_, _, _, _, ht', _⟩ | ⟨_, hcontra, _⟩
        · injection hcont with hE hS; rw [← hE, ← hS] at hnext
          rw [ht3] at ht'; simp [stepTerm] at ht'; subst ht'; exact hnext
        · rw [ht3] at ht'; simp [stepTerm] at ht'
        · rw [ht3] at ht'; simp [stepTerm] at ht'
        · cases hcontra
      let vSlAgg : Fe.Sonatina.H.Val := .agg [.ptr st3.blocks.size 0, .int 256 0]
      have hv13_3 : env3[v13]? = some (.ptr st3.blocks.size 0) := by simp [env3]
      have hfitsSl : Fe.Sonatina.H.Val.fitsIn S.module.structs vSlAgg (.struct sliceS) = true := by
        simp [vSlAgg, Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.Ty.fieldTys, hslLk]
      have hagg5 : stepInst S.ctx I env3 st4 (.aggMake (.struct sliceS) [.op (.var v13), .op (.imm 256 0)]) =
          .ok [vSlAgg] st4 := by
        simp [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, hv13_3, Fe.Sonatina.H.HSection.ctx, hhTypeSl, hfitsSl, vSlAgg]
      have hobjSl4 : ObjBlock st4 slBlk 64 := by
        obtain ⟨mb, hmb, hk, hsz, hby, h32⟩ := hobjSl3
        exact ⟨mb, (hkeep4 slBlk hslLt).trans hmb, hk, hsz, hby, h32⟩
      have hrangeSl : st4.range (.ptr slBlk 0) 64 = some (.at slBlk 0) := by
        obtain ⟨mb, hmb, _, hsz, _, _⟩ := hobjSl4
        simp [Fe.Sonatina.H.State.range, hmb, hsz]
      have hv4_5a : (env3.insert v17 vSlAgg)[v4]? = some (.ptr slBlk 0) := by
        dsimp only [env3, envIn]
        rw [env_insert_ne (Ne.symm hnd.2.2.2.2.1.2.2.2.1), env_insert_ne (Ne.symm hnd.2.2.2.2.1.2.2.1),
          env_insert_ne (Ne.symm hnd.2.2.2.2.1.2.1), env_insert_ne (Ne.symm hnd.2.2.2.2.1.1)]; simp
      have hv17_5a : (env3.insert v17 vSlAgg)[v17]? = some vSlAgg := by simp
      let st5 := st4.write (.at slBlk 0) vSlAgg.cells
      have hos5 : stepInst S.ctx I (env3.insert v17 vSlAgg) st4 (.objStore (.struct sliceS) (.var v4) (.var v17)) =
          .ok [] st5 := by
        simp only [stepInst, evalOp, hv4_5a, hv17_5a, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
          Fe.Sonatina.H.HSection.ctx, hhTypeSl, hfitsSl, Bool.and_self, hszSl, hrangeSl, st5, vSlAgg]
      have hblks4 : ExecBlocks S I f (env3.insert v17 vSlAgg) (some id5) id4 st5 o :=
        execBlocks_jump_cont hb5 hph5 ht5 hblks5 fun bo5 hbo5 => by
          rw [hbd5] at hbo5
          obtain ⟨env5a, hbv17, hbo5a⟩ := hbody_inst_ok hbo5 hagg5
          have henv5a := bindVals_one_insert hbv17; rw [henv5a] at hbo5a
          obtain ⟨env5b, hbvOS, hbo5b⟩ := hbody_inst_ok hbo5a hos5
          cases hbvOS
          exact hbody_nil hbo5b
      obtain ⟨prev2, hblks2⟩ := followEmptyJumps_exec hfol2 hblks4
      have hdisjObj2 : ∀ e ∈ G2.objs, e.block ≠ bufBlk ∧ e.block ≠ slBlk := by
        intro e he; rw [hG2eq] at he; exact hdisjObj e he
      have hdisjHeap2 : ∀ e ∈ G2.heap, e.block ≠ bufBlk ∧ e.block ≠ slBlk := by
        intro e he; rw [hG2eq] at he
        rcases List.mem_cons.mp he with rfl | he1
        · rw [he2blk]; exact ⟨by omega, by omega⟩
        · exact hdisjHeap e he1
      have hdisjWr2 : ∀ lo hi, (bufBlk, lo, hi) ∉ G2.written ∧ (slBlk, lo, hi) ∉ G2.written := by
        intro lo hi; rw [hG2eq]; exact hdisjWr lo hi
      have hrel5 : StRel G2 { sB with cells := sB.cells.push (some (.agg #[.ptr e2.addr, .int 0])), tys := sB.tys.push rtSl.ty } w2 st5 :=
        StRel.writeUnrelated hrel4 (fun e he => (hdisjObj2 e he).2)
          (fun e he => (hdisjHeap2 e he).2) (fun b' lo hi hm heq => (hdisjWr2 lo hi).2 (heq ▸ hm))
      obtain ⟨hobjSl5, hslWr0, hslWr1, hslLd0, hslLd1⟩ :=
        tempSlice_store_loads (b := st3.blocks.size) (o := 0) (len := 0) hobjSl4 (by decide) (by decide)
      have hbfBlk5 : st5.blocks[bufBlk]? = st3.blocks[bufBlk]? := by
        have h4eq : st4.blocks[bufBlk]? = st3.blocks[bufBlk]? := hkeep4 bufBlk hbfLt
        obtain ⟨mb, hmb, _, _, _, _⟩ := hobjBuf3
        dsimp only [st5]; rw [Fe.Sonatina.H.write_blocks_get?, h4eq, hmb]; simp [hneBS]
      have hobjBuf5 : ObjBlock st5 bufBlk 96 := by
        obtain ⟨mb, hmb, hk, hsz, hby, h32⟩ := hobjBuf3
        exact ⟨mb, hbfBlk5.trans hmb, hk, hsz, hby, h32⟩
      have hbfCells5 : ∀ off k, st5.cellsAt bufBlk off k = st3.cellsAt bufBlk off k := by
        intro off k; simp [Fe.Sonatina.H.State.cellsAt, hbfBlk5]
      have hbfLd5_0 : st5.load bufBlk 0 (.int 256) = some (.ptr e1Blk 0) :=
        load_ptr0_of_cells ((hbfCells5 0 32).trans hbfC0)
      have hbfLd5_2 : st5.load bufBlk 64 (.int 256) = some (.int 256 0) :=
        load_zero_of_cells ((hbfCells5 64 32).trans hbfC2)
      exact ⟨G2, w2, st5, e2, rtSl, suspended, prev2, hGle2, hG2eq,
        hobjBuf5, by rw [hbfCells5]; exact hbfWr0, hbfLd5_0,
        by rw [hbfCells5]; exact hbfWr2, hbfLd5_2,
        hobjSl5, hslWr0, by simpa [he2blk] using hslLd0, hslWr1, hslLd1,
        fun e he => (hdisjObj2 e he).1, fun e he => (hdisjHeap2 e he).1, fun lo hi => (hdisjWr2 lo hi).1,
        ⟨hYield, hResume, hrel5⟩, by simpa [he2blk, env3, vSlAgg] using hblks2⟩
    · have hoC : FOut.halt outC = .ret [.ptr st3.blocks.size 0] st4 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hoA2, hcs, _⟩ :=
          memSliceEmpty_sound (regionLen := regionLen) (creations := creations) (rest := rest) (oC := .halt outC)
            hsliceOk hrelB hbud hpend hnoSess hresV hflC hblkC hcallA
        cases hoA2; exact hcs hcallC
      cases hoC
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hoA, _⟩ :=
      memSliceEmpty_sound (regionLen := regionLen) (creations := creations) (rest := rest) (oC := .halt (.ends (.error .static)))
        hsliceOk hrelB hbud hpend hnoSess hresV hflC hblkC hcallA
    cases hoA

private theorem unpack_u256_agg {G : W} {s : InterpState} {vN : Value} {vU : Fe.Sonatina.H.Val}
    (h : ValRel G s (.agg (.cons (.word 256 false) .nil)) vN (some vU)) :
    ∃ (n : Nat), n < 2 ^ 256 ∧ vN = .agg #[.int n] ∧ vU = .agg [.int 256 n] := by
  cases vN with | agg xs => _ | _ => simp [ValRel] at h
  cases vU with | agg hs => _ | _ => simp [ValRel] at h
  cases hxs : xs.toList with | nil => simp [ValRel, FieldsRel, hxs] at h | cons x0 xt =>
  cases hs with | nil => simp [ValRel, FieldsRel, hxs] at h | cons h0 ht =>
  cases xt with | cons _ _ => simp [ValRel, FieldsRel, hxs] at h | nil =>
  cases ht with | cons _ _ => simp [ValRel, FieldsRel, hxs] at h | nil =>
  cases h0 with | int b n => _ | _ => cases x0 <;> simp [ValRel, FieldsRel, hxs] at h
  cases x0 with | int ni => _ | _ => simp [ValRel, FieldsRel, hxs] at h
  simp only [ValRel, FieldsRel, hxs, Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max, Fe.Sem.IntTy.pattern,
    decide_eq_true_eq, and_true] at h
  obtain ⟨hb, heq, _, hnn, hup⟩ := h; subst hb
  have hnn' : (0 : Int) ≤ ni := by simpa using hnn
  have hup' : ni < (2 ^ 256 : Nat) := by simp at hup; omega
  have hlt : n < 2 ^ 256 := by rw [heq, Int.emod_eq_of_lt hnn' hup']; omega
  have hni : ni = (n : Int) := by rw [heq, Int.emod_eq_of_lt hnn' hup']; omega
  subst hni
  have hxsEq : xs = #[.int n] := by have := congrArg List.toArray hxs; simpa [Array.toArray_toList] using this
  subst hxsEq
  exact ⟨n, hlt, rfl, rfl⟩

private theorem unpack_sendValue_args {G : W} {s : InterpState} {r : FnRec}
    {args : Array Value} {effects : Array (Nat × Ref)} {vs : List Fe.Sonatina.H.Val}
    (ha : ArgsRelB G s r args effects vs)
    (harity : r.arity = 4)
    (hparams : r.params = [
      ⟨.param 1, .agg (.cons (.word 256 false) .nil)⟩,
      ⟨.param 2, .word 256 false⟩,
      ⟨.param 3, .snap (.agg (.cons (.word 256 false) .nil))⟩]) :
    ∃ (addr gas wei weiCid0 : Nat) (weiPath0 : List CellStep) (weiX0 : Value),
      addr < 2 ^ 256 ∧ gas < 2 ^ 256 ∧ wei < 2 ^ 256 ∧
      args = #[args[0]!, .agg #[.int addr], .int gas, args[3]!] ∧
      vs = [.agg [.int 256 addr], .int 256 gas, .agg [.int 256 wei]] ∧
      ((args[3]! = .ref (.cell weiCid0 weiPath0) ∧ s.cells[weiCid0]? = some (some weiX0) ∧
          weiX0.get weiPath0 = .ok (.agg #[.int wei])) ∨
        args[3]! = .agg #[.int wei]) := by
  obtain ⟨hargsSz, hvsLen, hargAt, _⟩ := ha
  rw [harity] at hargsSz; rw [hparams] at hvsLen
  cases vs with | nil => simp at hvsLen | cons vAddrU vs1 =>
  cases vs1 with | nil => simp at hvsLen | cons vGasU vs2 =>
  cases vs2 with | nil => simp at hvsLen | cons vWeiU vs3 =>
  cases vs3 with | cons _ _ => simp at hvsLen | nil =>
  have hin1 := hargAt 0 ⟨.param 1, .agg (.cons (.word 256 false) .nil)⟩ vAddrU (by rw [hparams]; rfl) rfl
  have hin2 := hargAt 1 ⟨.param 2, .word 256 false⟩ vGasU (by rw [hparams]; rfl) rfl
  have hin3 := hargAt 2 ⟨.param 3, .snap (.agg (.cons (.word 256 false) .nil))⟩ vWeiU (by rw [hparams]; rfl) rfl
  simp only [InputRelB] at hin1 hin2 hin3
  obtain ⟨vAddrN, ha1, hvrAddr⟩ := hin1
  obtain ⟨vGasN, ha2, hvrGas⟩ := hin2
  obtain ⟨vWeiN, ha3, hvrWei⟩ := hin3
  obtain ⟨addr, haddrLt, rfl, rfl⟩ := unpack_u256_agg hvrAddr
  cases vGasU with | int bG gas => _ | _ => cases vGasN <;> simp [ValRel] at hvrGas
  cases vGasN with | int nG => _ | _ => simp [ValRel] at hvrGas
  simp only [ValRel, Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max, Fe.Sem.IntTy.pattern, decide_eq_true_eq] at hvrGas
  obtain ⟨hbG, hgasEq, _, hnnG, hupG⟩ := hvrGas; subst hbG
  have hnnG' : (0 : Int) ≤ nG := by simpa using hnnG
  have hupG' : nG < (2 ^ 256 : Nat) := by simp at hupG; omega
  have hgasLt : gas < 2 ^ 256 := by rw [hgasEq, Int.emod_eq_of_lt hnnG' hupG']; omega
  have hnGeq : nG = (gas : Int) := by rw [hgasEq, Int.emod_eq_of_lt hnnG' hupG']; omega
  subst hnGeq
  have hargsEq : args = #[args[0]!, .agg #[.int addr], .int gas, args[3]!] := by
    have ha0' : args[0]'(by omega) = args[0]! := (getElem!_pos args 0 (by omega)).symm
    have ha1' : args[1]'(by omega) = .agg #[.int addr] := by
      rw [Array.getElem?_eq_getElem (by omega)] at ha1; exact Option.some.inj ha1
    have ha2' : args[2]'(by omega) = .int gas := by
      rw [Array.getElem?_eq_getElem (by omega)] at ha2; exact Option.some.inj ha2
    have ha3' : args[3]'(by omega) = args[3]! := (getElem!_pos args 3 (by omega)).symm
    apply Array.ext (by simp [hargsSz])
    intro i hi _
    match i with
    | 0 => simpa using ha0'
    | 1 => simpa using ha1'
    | 2 => simpa using ha2'
    | 3 => simpa using ha3'
    | _ + 4 => omega
  have ha3Eq : args[3]! = vWeiN := by
    rw [getElem!_pos args 3 (by omega)]
    rw [Array.getElem?_eq_getElem (by omega)] at ha3
    exact Option.some.inj ha3
  rcases hvrWei with hvrSnap | ⟨_, hvrOwned⟩
  · cases vWeiN with | ref refW => _ | _ => exact absurd hvrSnap (by simp [ValRel])
    cases refW with | cell weiCid0 weiPath0 => _ | _ => exact absurd hvrSnap (by simp [ValRel])
    unfold ValRel at hvrSnap
    obtain ⟨_, weiX0, weiV, hweiCell, hweiGet, hvrWeiV⟩ := hvrSnap
    obtain ⟨wei, hweiLt, rfl, rfl⟩ := unpack_u256_agg hvrWeiV
    exact ⟨addr, gas, wei, weiCid0, weiPath0, weiX0, haddrLt, hgasLt, hweiLt, hargsEq, rfl,
      .inl ⟨ha3Eq, hweiCell, hweiGet⟩⟩
  · obtain ⟨wei, hweiLt, rfl, rfl⟩ := unpack_u256_agg hvrOwned
    exact ⟨addr, gas, wei, 0, [], .unit, haddrLt, hgasLt, hweiLt, hargsEq, rfl, .inr ha3Eq⟩

/-- Top-level Link 2 soundness for `Call::send_value<Evm>` (matching `FuncSim`'s `eventEmit_sound` interface). -/
theorem sendValue_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {B : Budgets} {r : FnRec} {fid : FuncId} {nparams : List Class} {unw : Bool}
    {G : W} {s : InterpState} {w : World} {hs : Fe.Sonatina.H.State}
    {args : Array Value} {effects : Array (Nat × Ref)}
    {vs : List Fe.Sonatina.H.Val} {o : FOut} {rest : List Frame}
    (hok : sendValueOk P S.module B r = true)
    (horig : r.origin = .body fid nparams unw)
    (hbud : G.req0 + G.spent + budgetOf B r.symbol < heapBudget)
    (ha : ArgsRelB G s r args effects vs)
    (hec : ErasedCapsRel P r args)
    (hrel : StRel G s w hs)
    (hrun : ExecFunc S I r.symbol vs hs o) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out →
      ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧
        OutMatches out e) := by
  unfold sendValueOk at hok
  rw [horig] at hok
  cases unw with
  | true => simp at hok
  | false =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hbud32, harity⟩, hparams⟩, hretCls⟩, hrest⟩ := hok
    cases hfU : S.module.func? r.symbol with
    | none => simp [hfU] at hrest
    | some f =>
      cases hbN : bodyOf P fid with
      | none => simp [hfU, hbN] at hrest
      | some b =>
        rw [hfU, hbN] at hrest; dsimp only at hrest
        obtain ⟨addr, gas, wei, weiCid0, weiPath0, weiX0, haddrLt, hgasLt, hweiLt, hargsEq, hvsEq, harg3⟩ :=
          unpack_sendValue_args ha harity hparams
        subst hvsEq
        -- Unpack U & N structure via split
        split at hrest; swap; · cases hrest
        rename_i a0 addrS a1 a2 weiS b0 hfp hb0h
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
        obtain ⟨⟨⟨_, _⟩, hph0⟩, hrest⟩ := hrest
        split at hrest; swap; · cases hrest
        rename_i v3 bufS bufS' v4 sliceS sliceS' id1 hbd0 ht0
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest
        obtain ⟨⟨⟨⟨hbufS, hbufS'⟩, hslS⟩, hslS'⟩, hrest⟩ := hrest
        subst bufS'; subst sliceS'
        cases hb1 : f.block? id1 with
        | none => simp [hb1] at hrest
        | some b1 =>
          rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
          obtain ⟨hph1, hrest⟩ := hrest
          split at hrest; swap; · cases hrest
          rename_i v5 bufS5 emptyU bufSs sv3 sv5 id3 hbd1 ht1
          simp only [Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hrest⟩ := hrest
          subst bufS5; subst bufSs; subst sv3; subst sv5
          cases hb3 : f.block? id3 with
          | none => simp [hb3] at hrest
          | some b3 =>
            rw [hb3] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hph3, hrest⟩ := hrest
            split at hrest; swap; · cases hrest
            rename_i v12 allocU v13 castU cv12 id5 hbd3 ht3
            simp only [Bool.and_eq_true, beq_iff_eq] at hrest
            obtain ⟨hcv12, hrest⟩ := hrest; subst cv12
            cases hb5 : f.block? id5 with
            | none => simp [hb5] at hrest
            | some b5 =>
              rw [hb5] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
              obtain ⟨hph5, hrest⟩ := hrest
              split at hrest; swap; · cases hrest
              rename_i v17 sliceS17 sliceSm mv13 sliceSs sv4 sv17 id4 hbd5 ht5
              simp only [Bool.and_eq_true, beq_iff_eq] at hrest
              obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hrest⟩ := hrest
              subst sliceS17; subst sliceSm; subst sliceSs; subst mv13; subst sv4; subst sv17
              cases hfol2 : followEmptyJumps f 2 id4 with
              | none => simp [hfol2] at hrest
              | some b2 =>
                rw [hfol2] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
                obtain ⟨hph2, hrest⟩ := hrest
                split at hrest; swap; · cases hrest
                rename_i v10 outS rawU ra0 ra1 ra2 rv4 rv3 id7 hbd2 ht2
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrest
                obtain ⟨⟨⟨⟨⟨⟨⟨_, hndU⟩, hra0⟩, hra1⟩, hra2⟩, hrv4⟩, hrv3⟩, hrest⟩ := hrest
                subst ra0; subst ra1; subst ra2; subst rv4; subst rv3
                cases hfol6 : followEmptyJumps f 5 id7 with
                | none => simp [hfol6] at hrest
                | some b6 =>
                  rw [hfol6] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hrest
                  obtain ⟨⟨⟨⟨⟨hph6, hbd6⟩, ht6⟩, hInN⟩, _⟩, hrest⟩ := hrest
                  cases hblk0 : b.blocks[0]? with
                  | none => simp [hblk0] at hrest
                  | some blk =>
                    rw [hblk0] at hrest; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hrest
                    obtain ⟨_, hrest⟩ := hrest
                    split at hrest; swap; · cases hrest
                    rename_i sid0 n3 csE emptyN argsE effE sid1 n4 f3 sid2 pthS1 tyS1 op4 sidD3 d3
                      sid4 n5 csSE sliceEmptyN argsSE effSE sid5 n6 pthB1 tyB1 lB1 sid6 n7 pthV0 tyV0
                      sid7 n8 cn5 pthV5 tyV5 sid8 n9 csR rawN argsR effR sid9 acc6 sid10 acc5
                      sidD1 pthD1 tyD1 nret hstmts htm
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff] at hrest
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hndN, hn3⟩, hn4⟩, hn5⟩, hn6⟩, hn7⟩, hn8⟩, hn9⟩,
                      hcallE⟩, hf3⟩, hpthS1⟩, hop4⟩, hd3⟩, hcallSE⟩, hpthB1⟩, hpthV0⟩, hcn5⟩, hpthV5⟩,
                      hct5⟩, hcallR⟩, hacc6⟩, hacc5⟩, hpthD1⟩, hnret⟩, hdrop3⟩, hdrop1⟩, hrt1Ty⟩,
                      hemptyOk⟩, hsliceOk⟩, hrawOk⟩ := hrest
                    subst pthS1; subst d3; subst pthB1; subst pthV0; subst cn5; subst pthV5
                    subst acc6; subst acc5; subst pthD1
                    -- Extract root info and drop info from hInN
                    have hInN' := hInN
                    unfold sendValueNInputsOk at hInN'
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hInN'
                    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hrtSz⟩, _⟩, hvsz⟩, _⟩, hrtMatch⟩ := hInN'
                    cases hrt0 : b.roots[0]? with
                    | none => simp [hrt0] at hrtMatch
                    | some rt0 =>
                      cases hrt1 : b.roots[1]? with
                      | none => simp [hrt0, hrt1] at hrtMatch
                      | some rt1 =>
                        rw [hrt0, hrt1] at hrtMatch; simp only [Bool.and_eq_true] at hrtMatch
                        obtain ⟨⟨hrt0K, hrt1K⟩, hInTail⟩ := hrtMatch
                        have hrt0kEq : rt0.kind = .paramPlace 1 := by
                          cases hk : rt0.kind with
                          | paramPlace n =>
                            rw [hk] at hrt0K
                            cases n with | zero => simp at hrt0K | succ m =>
                            cases m with | zero => rfl | succ _ => simp at hrt0K
                          | _ => simp [hk] at hrt0K
                        have hrt1kEq : ∃ nm1, rt1.kind = .localSlot nm1 := by
                          cases hk : rt1.kind <;> simp [hk] at hrt1K; exact ⟨_, rfl⟩
                        obtain ⟨nm1, hrt1k⟩ := hrt1kEq
                        have hrootsEq : b.roots = #[rt0, rt1] := by
                          apply Array.ext (by simp [hrtSz])
                          intro i hi _
                          match i with
                          | 0 => have := Array.getElem?_eq_some_iff.mp hrt0; exact this.2
                          | 1 => have := Array.getElem?_eq_some_iff.mp hrt1; exact this.2
                          | _ + 2 => omega
                        have htyD1Eq : rt1.ty = tyD1 := by simpa [hrt1] using hrt1Ty
                        subst htyD1Eq
                        -- Extract drop info and PlainErasedArg for arg0
                        generalize hInL : b.inputs.toList = ins at hInTail
                        cases ins with | nil => simp at hInTail | cons _ t1 =>
                        cases t1 with | nil => simp at hInTail | cons _ t2 =>
                        cases t2 with | nil => simp at hInTail | cons _ t3 =>
                        cases t3 with | nil => simp at hInTail | cons _ t4 =>
                        cases t4 with | cons _ _ => simp at hInTail | nil =>
                        split at hInTail; swap; · cases hInTail
                        rename_i sp0 sp2 sp3 sp1 hInEq
                        simp only [Bool.and_eq_true] at hInTail
                        obtain ⟨⟨_, hvi0Cap⟩, hdropR1⟩ := hInTail
                        cases htiD1 : P.types[rt1.ty]? with
                        | none => simp [htiD1] at hdropR1
                        | some tiD1 =>
                          rw [htiD1] at hdropR1; simp only [Bool.and_eq_true] at hdropR1
                          obtain ⟨hglD1, hdiM⟩ := hdropR1
                          cases hdiD1 : tiD1.dropImpl with
                          | none => simp [hdiD1] at hdiM
                          | some dropN =>
                            rw [hdiD1] at hdiM
                            -- PlainErasedArg for args[0]!
                            have hpe0 : PlainErasedArg args[0]! := by
                              apply hec 0 args[0]!
                              · unfold isErasedCapParamP
                                have hfuncFid : r.func? = some fid := by simp [FnRec.func?, horig]
                                have hnb := hbN; unfold bodyOf nBodyOf at hnb
                                cases hfnP : P.funcs[fid]? with
                                | none => simp [hfnP] at hnb
                                | some fnP =>
                                  rw [hfnP] at hnb
                                  cases hfkP : fnP.kind with
                                  | intrinsic _ _ _ _ => simp [hfkP] at hnb
                                  | body ow pr dr res b' =>
                                    simp [hfkP] at hnb; subst b'
                                    simp only [hfuncFid, Option.bind_some, hfnP, hfkP, isErasedCapParam, hparams]
                                    have hfind : ([ParamRec.mk (.param 1) (.agg (.cons (.word 256 false) .nil)),
                                        ⟨.param 2, .word 256 false⟩,
                                        ⟨.param 3, .snap (.agg (.cons (.word 256 false) .nil))⟩].find?
                                        (fun x => x.input == .param 0)) = none := rfl
                                    rw [hfind]; simp only [Option.map_none, Option.getD_none, beq_self_eq_true, Bool.true_and]
                                    rw [Array.any_eq_true]
                                    have hinSz4 : b.inputs.size = 4 := by rw [← Array.length_toList, hInL]; rfl
                                    refine ⟨0, by omega, ?_⟩
                                    have hi0 : b.inputs[0]'(by omega) = ⟨.param 0 sp0 false, .value 0⟩ := by
                                      have : b.inputs[0]? = some ⟨.param 0 sp0 false, .value 0⟩ := by rw [← Array.getElem?_toList, hInL, hInEq]; rfl
                                      exact Option.some.inj ((Array.getElem?_eq_getElem (by omega)).symm.trans this)
                                    rw [hi0]; dsimp only
                                    cases hv0 : b.values[0]? with
                                    | none => simp [hv0] at hvi0Cap
                                    | some vi0 =>
                                      rw [hv0] at hvi0Cap; dsimp only at hvi0Cap ⊢
                                      cases hti0 : P.types[vi0.ty]? with
                                      | none => simp [hti0] at hvi0Cap
                                      | some ti0 =>
                                        rw [hti0] at hvi0Cap; dsimp only at hvi0Cap ⊢
                                        cases hk0 : ti0.kind <;> simp [hti0, hk0] at hvi0Cap ⊢
                              · rw [hargsEq]; rfl
                            -- Enter send_value on N side
                            obtain ⟨evmRef, sE, weiCid, weiPath, weiX, _, hsEsz, hsElt,
                              haddrCellE, hbufCellE, hweiCellE, hweiGet, hweiNe1, hnf, hent⟩ :=
                              enterSendValue (host := specHost regionLen creations) (I := I)
                                (arg0 := args[0]!) (arg3 := args[3]!) (addr := addr) (gas := gas) (wei := wei)
                                (weiCid0 := weiCid0) (weiPath0 := weiPath0) (weiX0 := weiX0)
                                (effects := effects) (s := s) (w := w)
                                hbN hInN hrt0 hrt1 hpe0 harg3
                            have hrelE : StRel G sE w hs :=
                              StRel.cellsAgree hrel fun e he => by
                                obtain ⟨_, hx, _⟩ := hrel.objs.cell e he
                                exact hsElt e.cell (Array.getElem?_eq_some_iff.mp hx).1
                            have hbudHs : hs.heapReq < heapBudget := by have := hrel.req; omega
                            -- Unpack ExecFunc on U side
                            cases hrun with
                            | mk hfU' hblks0 hbind0 hrun0 =>
                              rename_i env0U
                              rw [hfU] at hfU'; cases hfU'
                              rw [hb0h] at hblks0; cases hblks0
                              rw [hfp] at hbind0
                              have henv0Eq : env0U = (((({} : HEnv).insert a0 (.agg [.int 256 addr])).insert a1 (.int 256 gas)).insert a2 (.agg [.int 256 wei])) := by
                                unfold bindVals at hbind0
                                split at hbind0
                                · cases hbind0; rfl
                                · cases hbind0
                              rw [henv0Eq] at hrun0
                              -- Wait: hrun0 has env0 directly after simp [bindParams]!
                              have hndU6 : [a0, a1, a2, v3, v4, v5].Nodup := by
                                simp only [List.nodup_cons, List.mem_cons, not_or] at hndU ⊢
                                exact ⟨⟨hndU.1.1, hndU.1.2.1, hndU.1.2.2.1, hndU.1.2.2.2.1, hndU.1.2.2.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndU.2.1.1, hndU.2.1.2.1, hndU.2.1.2.2.1, hndU.2.1.2.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndU.2.2.1.1, hndU.2.2.1.2.1, hndU.2.2.1.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndU.2.2.2.1.1, hndU.2.2.2.1.2.1, List.not_mem_nil⟩,
                                  ⟨hndU.2.2.2.2.1.1, List.not_mem_nil⟩, List.not_mem_nil, List.nodup_nil⟩
                              have hndU9 : [a0, a1, a2, v3, v4, v5, v12, v13, v17].Nodup := by
                                simp only [List.nodup_cons, List.mem_cons, not_or] at hndU ⊢
                                refine ⟨⟨hndU.1.1, hndU.1.2.1, hndU.1.2.2.1, hndU.1.2.2.2.1, hndU.1.2.2.2.2.1,
                                  hndU.1.2.2.2.2.2.1, hndU.1.2.2.2.2.2.2.1, hndU.1.2.2.2.2.2.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndU.2.1.1, hndU.2.1.2.1, hndU.2.1.2.2.1, hndU.2.1.2.2.2.1, hndU.2.1.2.2.2.2.1,
                                  hndU.2.1.2.2.2.2.2.1, hndU.2.1.2.2.2.2.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndU.2.2.1.1, hndU.2.2.1.2.1, hndU.2.2.1.2.2.1, hndU.2.2.1.2.2.2.1,
                                  hndU.2.2.1.2.2.2.2.1, hndU.2.2.1.2.2.2.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndU.2.2.2.1.1, hndU.2.2.2.1.2.1, hndU.2.2.2.1.2.2.1, hndU.2.2.2.1.2.2.2.1,
                                  hndU.2.2.2.1.2.2.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndU.2.2.2.2.1.1, hndU.2.2.2.2.1.2.1, hndU.2.2.2.2.1.2.2.1,
                                  hndU.2.2.2.2.1.2.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndU.2.2.2.2.2.1.1, hndU.2.2.2.2.2.1.2.1, hndU.2.2.2.2.2.1.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndU.2.2.2.2.2.2.1.1, hndU.2.2.2.2.2.2.1.2.1, List.not_mem_nil⟩,
                                  ⟨hndU.2.2.2.2.2.2.2.1.1, List.not_mem_nil⟩, List.not_mem_nil, List.nodup_nil⟩
                              have hb0_self : f.block? b0.id = some b0 := by
                                cases hbl : f.blocks with
                                | nil => simp [hbl] at hb0h
                                | cons hd tl => simp [hbl] at hb0h; subst hb0h; simp [Fe.Sonatina.H.HFunc.block?, hbl]
                              -- Define initial frame fr0 and its metadata once
                              let rootsArr0 : Array (Option Ref) := #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) [])]
                              let frBase0 : Frame :=
                                { func := fid, body := b, block := 0, stmt := 0,
                                  env := Array.replicate b.values.size none, roots := rootsArr0,
                                  borrows := #[], pending := none, sessions := #[],
                                  flags := (b.drops.map (·.flags)).getD #[] }
                              let frA0 := frBase0.setVal 0 (.ref evmRef)
                              let frB0 := frA0.setVal 1 (.int gas)
                              let fr0 := frB0.setVal 2 (.ref (.cell weiCid weiPath))
                              have hszBase0 : frBase0.env.size = b.values.size := Array.size_replicate
                              have hszA0 : frA0.env.size = b.values.size := by dsimp only [frA0]; rw [Frame.setVal_env_size, hszBase0]
                              have hszB0 : frB0.env.size = b.values.size := by dsimp only [frB0]; rw [Frame.setVal_env_size, hszA0]
                              have hszFr0 : fr0.env.size = b.values.size := by dsimp only [fr0]; rw [Frame.setVal_env_size, hszB0]
                              have hrtFr0 : fr0.roots = rootsArr0 :=
                                setVal_roots_eq (fr := frB0) hrootsEq hrt0kEq hrt1k
                                  (setVal_roots_eq (fr := frA0) hrootsEq hrt0kEq hrt1k
                                    (setVal_roots_eq (fr := frBase0) hrootsEq hrt0kEq hrt1k rfl))
                              have h0_0 : fr0.env[0]? = some (some (.ref evmRef)) := by
                                dsimp only [fr0, frB0, frA0]
                                rw [setVal_env_ne (by decide : (0 : Nat) ≠ 2), setVal_env_ne (by decide : (0 : Nat) ≠ 1)]
                                exact Fe.Link2.setVal_env_self (show 0 < frBase0.env.size by rw [hszBase0]; omega)
                              have h0_1 : fr0.env[1]? = some (some (.int gas)) := by
                                dsimp only [fr0, frB0]
                                rw [setVal_env_ne (by decide : (1 : Nat) ≠ 2)]
                                exact Fe.Link2.setVal_env_self (show 1 < frA0.env.size by rw [hszA0]; omega)
                              have h0_2 : fr0.env[2]? = some (some (.ref (.cell weiCid weiPath))) :=
                                Fe.Link2.setVal_env_self (show 2 < frB0.env.size by rw [hszB0]; omega)
                              -- Step U b0 + b1
                              obtain ⟨G1, w1, st3, e1, hGle1, hG1eq, he1blk, hreq3, hst3Sz,
                                hobjBuf3, hbfC0, hbfC2, hbfWr0, hbfWr2, hobjSl3,
                                hdisjObj1, hdisjHeap1, hdisjWr1, hrel3, hretEmpty, hblks3⟩ :=
                                sendValueU_b0b1 (regionLen := regionLen) (creations := creations)
                                  (rEmpty := { fr0 with work := [], pending := some ⟨.define n3, #[]⟩ } :: rest)
                                  hb0_self hph0 hbd0 ht0 hb1 hph1 hbd1 ht1 hbufS hslS hndU6 hemptyOk hrelE hbudHs hrun0
                              -- Extract block statements for N-side
                              have hs0 : blk.statements[0]? = some ⟨sid0, .define n3 (.call csE emptyN #[] #[])⟩ := by
                                unfold callArgsIs argVals at hcallE
                                simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq, List.map_eq_nil_iff, Array.toList_eq_nil_iff] at hcallE
                                rw [← Array.getElem?_toList, hstmts]; simp [hcallE.1, hcallE.2]
                              have hs1 : blk.statements[1]? = some ⟨sid1, .define n4 (.forward f3)⟩ := by rw [← Array.getElem?_toList, hstmts]; rfl
                              have hs2 : blk.statements[2]? = some ⟨sid2, .store ⟨.root 1, #[], tyS1⟩ op4⟩ := by rw [← Array.getElem?_toList, hstmts]; rfl
                              have hs3 : blk.statements[3]? = some ⟨sidD3, .drop (.value n3)⟩ := by rw [← Array.getElem?_toList, hstmts]; rfl
                              have hs4 : blk.statements[4]? = some ⟨sid4, .define n5 (.call csSE sliceEmptyN #[] #[])⟩ := by
                                unfold callArgsIs argVals at hcallSE
                                simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq, List.map_eq_nil_iff, Array.toList_eq_nil_iff] at hcallSE
                                rw [← Array.getElem?_toList, hstmts]; simp [hcallSE.1, hcallSE.2]
                              have hs5 : blk.statements[5]? = some ⟨sid5, .define n6 (.borrow ⟨.root 1, #[], tyB1⟩ .mut lB1)⟩ := by rw [← Array.getElem?_toList, hstmts]; rfl
                              have hs6 : blk.statements[6]? = some ⟨sid6, .define n7 (.makeView ⟨.root 0, #[], tyV0⟩ .read)⟩ := by rw [← Array.getElem?_toList, hstmts]; rfl
                              have hs7 : blk.statements[7]? = some ⟨sid7, .define n8 (.makeView ⟨.capabilityTarget n5, #[], tyV5⟩ .read)⟩ := by rw [← Array.getElem?_toList, hstmts]; rfl
                              have hs8 : blk.statements[8]? = some ⟨sid8, .define n9 (.call csR rawN argsR #[])⟩ := by
                                unfold callArgsIs at hcallR; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hcallR
                                rw [← Array.getElem?_toList, hstmts]; simp [hcallR.1]
                              have hs9 : blk.statements[9]? = some ⟨sid9, .«end» n6⟩ := by rw [← Array.getElem?_toList, hstmts]; rfl
                              have hs10 : blk.statements[10]? = some ⟨sid10, .«end» n5⟩ := by rw [← Array.getElem?_toList, hstmts]; rfl
                              have hs11 : blk.statements[11]? = some ⟨sidD1, .drop (.place ⟨.root 1, #[], rt1.ty⟩)⟩ := by rw [← Array.getElem?_toList, hstmts]; rfl
                              have hs12 : blk.statements[12]? = none := by rw [← Array.getElem?_toList, hstmts]; rfl
                              have hemptyBody : (nBodyOf P emptyN).isSome = true := by
                                cases h : nBodyOf P emptyN with | none => simp [memBufEmptyOk, bodyOf, h] at hemptyOk | some _ => rfl
                              have hseBody : (nBodyOf P sliceEmptyN).isSome = true := by
                                cases h : nBodyOf P sliceEmptyN with
                                | none =>
                                  unfold memSliceEmptyNOk at hsliceOk; unfold nBodyOf at h
                                  cases hfn : P.funcs[sliceEmptyN]? with | none => simp [hfn] at hsliceOk | some fn =>
                                    rw [hfn] at hsliceOk h; cases hk : fn.kind <;> simp [hk] at hsliceOk h
                                | some _ => rfl
                              have hrawBody : (nBodyOf P rawN).isSome = true := by
                                cases h : nBodyOf P rawN with | none => simp [rawCallOk, bodyOf, h] at hrawOk | some _ => rfl
                              have hndN5 : [0, 1, 2, n3, n4].Nodup := by
                                simp only [List.nodup_cons, List.mem_cons, not_or] at hndN ⊢
                                exact ⟨⟨hndN.1.1, hndN.1.2.1, hndN.1.2.2.1, hndN.1.2.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndN.2.1.1, hndN.2.1.2.1, hndN.2.1.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndN.2.2.1.1, hndN.2.2.1.2.1, List.not_mem_nil⟩,
                                  ⟨hndN.2.2.2.1.1, List.not_mem_nil⟩, List.not_mem_nil, List.nodup_nil⟩
                              have hndN7 : [0, 1, 2, n5, n6, n7, n8].Nodup := by
                                simp only [List.nodup_cons, List.mem_cons, not_or] at hndN ⊢
                                refine ⟨⟨hndN.1.1, hndN.1.2.1, hndN.1.2.2.2.2.1, hndN.1.2.2.2.2.2.1,
                                  hndN.1.2.2.2.2.2.2.1, hndN.1.2.2.2.2.2.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndN.2.1.1, hndN.2.1.2.2.2.1, hndN.2.1.2.2.2.2.1,
                                  hndN.2.1.2.2.2.2.2.1, hndN.2.1.2.2.2.2.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndN.2.2.1.2.2.1, hndN.2.2.1.2.2.2.1, hndN.2.2.1.2.2.2.2.1,
                                  hndN.2.2.1.2.2.2.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndN.2.2.2.2.2.1.1, hndN.2.2.2.2.2.1.2.1, hndN.2.2.2.2.2.1.2.2.1, List.not_mem_nil⟩,
                                  ⟨hndN.2.2.2.2.2.2.1.1, hndN.2.2.2.2.2.2.1.2.1, List.not_mem_nil⟩,
                                  ⟨hndN.2.2.2.2.2.2.2.1.1, List.not_mem_nil⟩, List.not_mem_nil, List.nodup_nil⟩
                              have hne56 : n5 ≠ n6 := by
                                simp only [List.nodup_cons, List.mem_cons, not_or] at hndN
                                exact hndN.2.2.2.2.2.1.1
                              -- Step N stmts 0..3
                              obtain ⟨fr4, hst0_4, h4_fn, h4_b, h4_blk, h4_st, h4_w, h4_br, h4_ss, h4_pn, h4_rt, h4_sz, h4_0, h4_1, h4_2⟩ :=
                                sendValueN_prefix (regionLen := regionLen) (creations := creations) (I := I) (rest := rest)
                                  (addrCid := s.cells.size) (bufCid := s.cells.size + 1) (e1Addr := e1.addr)
                                  (evmRef := evmRef) (gas := gas) (weiCid := weiCid) (weiPath := weiPath) (fr0 := fr0)
                                  hnf hrootsEq hrt0kEq hrt1k hblk0 hs0 hs1 hs2 hs3 hf3 hop4 hndN5 hn3 hn4
                                  hemptyBody hdrop3 hbufCellE rfl rfl rfl rfl rfl rfl rfl rfl hrtFr0 hszFr0 h0_0 h0_1 h0_2 hretEmpty
                              let sB : InterpState := { sE with cells := sE.cells.set (s.cells.size + 1) (some (.agg #[.ptr e1.addr, .int 0, .int 0])) (Array.getElem?_eq_some_iff.mp hbufCellE).1 }
                              have hrel3B : StRel G1 sB w1 st3 :=
                                StRel.cellsAgree hrel3 fun e he => by
                                  rw [hG1eq] at he
                                  obtain ⟨_, hx, _⟩ := hrel.objs.cell e he
                                  have hlt : e.cell < s.cells.size := (Array.getElem?_eq_some_iff.mp hx).1
                                  exact Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hbufCellE).1 (by omega)
                              -- Step U b3 + b5 + followEmptyJumps to b2
                              let caller4 : Frame := { fr4 with work := [], pending := some ⟨.define n5, #[]⟩ }
                              obtain ⟨G2, w2, st5, e2, rtSl, suspended, prev2, hGle2, hG2eq,
                                hobjBuf5, hbfWr5_0, hbfLd5_0, hbfWr5_2, hbfLd5_2,
                                hobjSl5, hslWr5_0, hslLd5_0, hslWr5_1, hslLd5_1,
                                hnoObjB, hnoHeapB, hnoWrB, ⟨hYield, hResume, hrel5⟩, hblks2⟩ :=
                                sendValueU_b3b5 (regionLen := regionLen) (creations := creations)
                                  (caller := caller4) (resV := n5) (rest := rest)
                                  hb3 hph3 hbd3 ht3 hb5 hph5 hbd5 ht5 hfol2 hslS hndU9 hsliceOk hrel3B
                                  (by rw [hreq3]; exact hbudHs) (by omega) (by omega) (by omega)
                                  hobjBuf3 hbfC0 hbfC2 hbfWr0 hbfWr2 hobjSl3 hdisjObj1 hdisjHeap1 hdisjWr1
                                  rfl (by simp [caller4, h4_ss]) (by simp [caller4, h4_sz, hn5])
                                  (by simp [caller4, h4_b]; exact hnf)
                                  ⟨blk, ⟨sid4, .define n5 (.call csSE sliceEmptyN #[] #[])⟩,
                                    by simp [caller4, h4_b, h4_blk]; exact hblk0,
                                    by simp [caller4, h4_st]; exact hs4⟩
                                  hblks3
                              let sSl : InterpState := { sB with cells := sB.cells.push (some (.agg #[.ptr e2.addr, .int 0])), tys := sB.tys.push rtSl.ty }
                              -- Step N stmts 4..7
                              obtain ⟨fr8, hst4_8, h8_fn, h8_b, h8_blk, h8_st, h8_w, h8_br, h8_ss, h8_pn, h8_rt, h8_sz,
                                h8_0, h8_1, h8_2, h8_6, h8_7, h8_8⟩ :=
                                sendValueN_mid (regionLen := regionLen) (creations := creations) (I := I) (rest := rest)
                                  (slCid := sB.cells.size) (sSl := sSl) (w2 := w2)
                                  hnf hrootsEq hrt0kEq hrt1k hblk0 hs4 hs5 hs6 hs7 hndN7 hn5 hn6 hn7 hn8 hct5 hseBody
                                  h4_fn h4_b h4_blk h4_st h4_w h4_br h4_ss h4_pn h4_rt h4_sz h4_0 h4_1 h4_2
                                  (by simpa [caller4, h4_ss] using hYield)
                              -- Step U b2: call rawU
                              have hb2_self : f.block? b2.id = some b2 := followEmptyJumps_block? hfol2
                              have hndU_all := hndU
                              simp only [List.nodup_cons, List.mem_cons, not_or] at hndU_all
                              let envB2 : HEnv := (((((((((({} : HEnv).insert a0 (.agg [.int 256 addr])).insert a1 (.int 256 gas)).insert a2 (.agg [.int 256 wei])).insert
                                v3 (.ptr hs.blocks.size 0)).insert v4 (.ptr (hs.blocks.size + 1) 0)).insert
                                v5 (.agg [.ptr e1.block 0, .int 256 0, .int 256 0])).insert
                                v12 (.ptr e2.block 0)).insert v13 (.ptr e2.block 0)).insert v17 (.agg [.ptr e2.block 0, .int 256 0]))
                              have hargsRawU : ([Fe.Sonatina.Operand.var a0, .var a1, .var a2, .var v4, .var v3]).mapM (evalOp envB2) =
                                  some [.agg [.int 256 addr], .int 256 gas, .agg [.int 256 wei], .ptr (hs.blocks.size + 1) 0, .ptr hs.blocks.size 0] := by
                                have ha0' : envB2[a0]? = some (.agg [.int 256 addr]) := by
                                  dsimp only [envB2]
                                  rw [env_insert_ne (Ne.symm hndU_all.1.2.2.2.2.2.2.2.1), env_insert_ne (Ne.symm hndU_all.1.2.2.2.2.2.2.1),
                                    env_insert_ne (Ne.symm hndU_all.1.2.2.2.2.2.1), env_insert_ne (Ne.symm hndU_all.1.2.2.2.2.1),
                                    env_insert_ne (Ne.symm hndU_all.1.2.2.2.1), env_insert_ne (Ne.symm hndU_all.1.2.2.1),
                                    env_insert_ne (Ne.symm hndU_all.1.2.1), env_insert_ne (Ne.symm hndU_all.1.1)]; simp
                                have ha1' : envB2[a1]? = some (.int 256 gas) := by
                                  dsimp only [envB2]
                                  rw [env_insert_ne (Ne.symm hndU_all.2.1.2.2.2.2.2.2.1), env_insert_ne (Ne.symm hndU_all.2.1.2.2.2.2.2.1),
                                    env_insert_ne (Ne.symm hndU_all.2.1.2.2.2.2.1), env_insert_ne (Ne.symm hndU_all.2.1.2.2.2.1),
                                    env_insert_ne (Ne.symm hndU_all.2.1.2.2.1), env_insert_ne (Ne.symm hndU_all.2.1.2.1),
                                    env_insert_ne (Ne.symm hndU_all.2.1.1)]; simp
                                have ha2' : envB2[a2]? = some (.agg [.int 256 wei]) := by
                                  dsimp only [envB2]
                                  rw [env_insert_ne (Ne.symm hndU_all.2.2.1.2.2.2.2.2.1), env_insert_ne (Ne.symm hndU_all.2.2.1.2.2.2.2.1),
                                    env_insert_ne (Ne.symm hndU_all.2.2.1.2.2.2.1), env_insert_ne (Ne.symm hndU_all.2.2.1.2.2.1),
                                    env_insert_ne (Ne.symm hndU_all.2.2.1.2.1), env_insert_ne (Ne.symm hndU_all.2.2.1.1)]; simp
                                have hv3' : envB2[v3]? = some (.ptr hs.blocks.size 0) := by
                                  dsimp only [envB2]
                                  rw [env_insert_ne (Ne.symm hndU_all.2.2.2.1.2.2.2.2.1), env_insert_ne (Ne.symm hndU_all.2.2.2.1.2.2.2.1),
                                    env_insert_ne (Ne.symm hndU_all.2.2.2.1.2.2.1), env_insert_ne (Ne.symm hndU_all.2.2.2.1.2.1),
                                    env_insert_ne (Ne.symm hndU_all.2.2.2.1.1)]; simp
                                have hv4' : envB2[v4]? = some (.ptr (hs.blocks.size + 1) 0) := by
                                  dsimp only [envB2]
                                  rw [env_insert_ne (Ne.symm hndU_all.2.2.2.2.1.2.2.2.1), env_insert_ne (Ne.symm hndU_all.2.2.2.2.1.2.2.1),
                                    env_insert_ne (Ne.symm hndU_all.2.2.2.2.1.2.1), env_insert_ne (Ne.symm hndU_all.2.2.2.2.1.1)]; simp
                                simp [evalOp, ha0', ha1', ha2', hv3', hv4']
                              -- Cells in sSl for rawCall_sound
                              have haddrCellSl : sSl.cells[s.cells.size]? = some (some (.agg #[.int addr])) := by
                                have hltB : s.cells.size < sB.cells.size := by simp [sB]; omega
                                have hne : s.cells.size + 1 ≠ s.cells.size := by omega
                                dsimp only [sSl]
                                rw [Array.getElem?_push_lt hltB, ← Array.getElem?_eq_getElem hltB]
                                dsimp only [sB]; rw [Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hbufCellE).1 hne]; exact haddrCellE
                              have hweiCellSl : sSl.cells[weiCid]? = some (some weiX) := by
                                have hltW : weiCid < sE.cells.size := (Array.getElem?_eq_some_iff.mp hweiCellE).1
                                have hltB : weiCid < sB.cells.size := by simp [sB]; omega
                                dsimp only [sSl]
                                rw [Array.getElem?_push_lt hltB, ← Array.getElem?_eq_getElem hltB]
                                dsimp only [sB]; rw [Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hbufCellE).1 hweiNe1.symm]; exact hweiCellE
                              have hslCellSl : sSl.cells[sB.cells.size]? = some (some (.agg #[.ptr e2.addr, .int 0])) :=
                                Array.getElem?_push_size
                              have hbfCellSl : sSl.cells[s.cells.size + 1]? = some (some (.agg #[.ptr e1.addr, .int 0, .int 0])) := by
                                have hltB : s.cells.size + 1 < sB.cells.size := by simp [sB]; omega
                                dsimp only [sSl]
                                rw [Array.getElem?_push_lt hltB]
                                simp [sB]
                              have heffR : effR = #[] := by
                                unfold callArgsIs at hcallR
                                simpa [Array.isEmpty_iff] using (Bool.and_eq_true _ _ |>.mp hcallR).1
                              subst heffR
                              have hnoWrB' : ∀ b' lo hi, (b', lo, hi) ∈ G2.written → b' ≠ hs.blocks.size :=
                                fun b' lo hi hm heq => hnoWrB lo hi (heq ▸ hm)
                              -- Prepare N-side suffix
                              obtain ⟨hSufExit, hSufRet⟩ := sendValueN_suffix (regionLen := regionLen) (creations := creations)
                                (I := I) (e1Addr := e1.addr) (rest := rest)
                                hnf hblk0 hs8 hs9 hs10 hs11 hs12 htm hcallR hnret hne56 hn9 hrawBody hdrop1
                                htiD1 hglD1 hdiD1 hrootsEq hrt0kEq hrt1k hdiM
                                h8_fn h8_b h8_blk h8_st h8_w h8_br h8_ss h8_pn h8_rt h8_sz h8_0 h8_1 h8_2 h8_6 h8_7 h8_8
                                hResume
                              -- Split on rawU call outcome
                              rcases execBlocks_call1_jump_sv hb2_self hph2 hbd2 ht2 hargsRawU hblks2 with
                                ⟨valR, st6, hcallRaw, hblks7⟩ | ⟨outR, hcallRaw, hoHaltR⟩
                              · rcases rawCall_sound (regionLen := regionLen) (creations := creations)
                                    (evmRef := evmRef) (addrCid := s.cells.size) (weiCid := weiCid) (slCid := sB.cells.size)
                                    (bufCid := s.cells.size + 1) (slAddr := e2.addr) (bufAddr := e1.addr)
                                    (rest := { fr8 with work := [], pending := some ⟨.define n9, #[]⟩ } :: rest)
                                    hrawOk hrel5 haddrLt hgasLt hweiLt
                                    hobjSl5 hslWr5_0 hslLd5_0 rfl rfl hslWr5_1 hslLd5_1
                                    hobjBuf5 hnoObjB hnoHeapB hnoWrB' hbfWr5_0 hbfLd5_0 rfl hbfWr5_2 hbfLd5_2
                                    haddrCellSl hweiCellSl hweiGet hslCellSl hbfCellSl hcallRaw with
                                  ⟨hcontra, _⟩ | ⟨z, w', st6', hz01, hretRawU, hretRawN, hrel6⟩
                                · cases hcontra
                                · cases hretRawU
                                  obtain ⟨prev6, hblks6⟩ := followEmptyJumps_exec hfol6 hblks7
                                  have hb6_self : f.block? b6.id = some b6 := followEmptyJumps_block? hfol6
                                  have hv10' : (envB2.insert v10 (.agg [.int 1 z, .int 256 (UInt256.ofNat w'.returnData.size).toNat]))[v10]? =
                                      some (.agg [.int 1 z, .int 256 (UInt256.ofNat w'.returnData.size).toNat]) := by simp
                                  have hoRet : o = .ret [.agg [.int 1 z, .int 256 (UInt256.ofNat w'.returnData.size).toNat]] st6 :=
                                    execBlocks_ret_var_sv hb6_self hph6 hbd6 ht6 hv10' hblks6
                                  constructor
                                  · intro vals hs' hoEq
                                    rw [hoRet] at hoEq; cases hoEq
                                    have hsSetEq : ({ sSl with cells := sSl.cells.set (s.cells.size + 1) (some (.agg #[.ptr e1.addr, .int 0, .int 0])) (Array.getElem?_eq_some_iff.mp hbfCellSl).1 } : InterpState) = sSl := by
                                      have hcs : sSl.cells.set (s.cells.size + 1) (some (.agg #[.ptr e1.addr, .int 0, .int 0])) (Array.getElem?_eq_some_iff.mp hbfCellSl).1 = sSl.cells := by
                                        apply Array.ext (by simp)
                                        intro i hi _
                                        by_cases h : i = s.cells.size + 1
                                        · subst h
                                          simp only [Array.getElem_set_self]
                                          have hbf := hbfCellSl
                                          rw [Array.getElem?_eq_getElem (by simp at hi; exact hi)] at hbf
                                          exact (Option.some.inj hbf).symm
                                        · exact Array.getElem_set_ne (Array.getElem?_eq_some_iff.mp hbfCellSl).1 (by simp at hi; exact hi) (Ne.symm h)
                                      show ({ sSl with cells := _ } : InterpState) = sSl
                                      rw [hcs]
                                    rw [hsSetEq] at hretRawN
                                    obtain ⟨frR, hst8_R, hretR⟩ := hSufRet z (UInt256.ofNat w'.returnData.size).toNat sSl w' hbfCellSl hretRawN
                                    refine ⟨G2, .agg #[.bool (decide ((z : Int) != 0)), .int (UInt256.ofNat w'.returnData.size).toNat],
                                      sSl, w', W.le_trans hGle1 hGle2, ?_, ?_, ?_, ?_, hrel6⟩
                                    · rw [hG2eq, hG1eq]; dsimp only; omega
                                    · -- CellsKeep s.cells.size s sSl G G2
                                      have hcellsAgree : ∀ id < s.cells.size, sSl.cells[id]? = s.cells[id]? := by
                                        intro id hid
                                        have hne1 : s.cells.size + 1 ≠ id := by omega
                                        have hltB : id < sB.cells.size := by simp [sB]; omega
                                        dsimp only [sSl]
                                        rw [Array.getElem?_push_lt hltB, ← Array.getElem?_eq_getElem hltB]
                                        dsimp only [sB]
                                        rw [Array.getElem?_set_ne (Array.getElem?_eq_some_iff.mp hbufCellE).1 hne1, hsElt id hid]
                                      refine ⟨by simp [sSl, sB]; omega,
                                        fun id hid _ => hcellsAgree id hid,
                                        fun e he _ => ⟨e, by rw [hG2eq, hG1eq] at he; exact he, rfl⟩,
                                        fun id hid x hx => ⟨x, (hcellsAgree id hid).trans hx⟩⟩
                                    · -- ReturnsTo
                                      rw [hargsEq]
                                      exact ⟨_, sE, w, frR, hent, hst0_4.trans (hst4_8.trans hst8_R), hretR⟩
                                    · -- ValRel
                                      rw [hretCls]
                                      have hlt : (UInt256.ofNat w'.returnData.size).toNat < 2 ^ 256 :=
                                        (UInt256.ofNat w'.returnData.size).val.isLt
                                      simp only [List.head?_cons, ValRel, FieldsRel,
                                        Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max, Fe.Sem.IntTy.pattern,
                                        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, true_and, and_true]
                                      refine ⟨by rcases hz01 with rfl | rfl <;> decide, ?_, by decide, by omega, by omega⟩
                                      rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
                                      exact (Int.toNat_natCast _).symm
                                  · intro out hoEq; rw [hoRet] at hoEq; cases hoEq
                              · rcases rawCall_sound (regionLen := regionLen) (creations := creations)
                                    (evmRef := evmRef) (addrCid := s.cells.size) (weiCid := weiCid) (slCid := sB.cells.size)
                                    (bufCid := s.cells.size + 1) (slAddr := e2.addr) (bufAddr := e1.addr)
                                    (rest := { fr8 with work := [], pending := some ⟨.define n9, #[]⟩ } :: rest)
                                    hrawOk hrel5 haddrLt hgasLt hweiLt
                                    hobjSl5 hslWr5_0 hslLd5_0 rfl rfl hslWr5_1 hslLd5_1
                                    hobjBuf5 hnoObjB hnoHeapB hnoWrB' hbfWr5_0 hbfLd5_0 rfl hbfWr5_2 hbfLd5_2
                                    haddrCellSl hweiCellSl hweiGet hslCellSl hbfCellSl hcallRaw with
                                  ⟨hStatic, hexRawN⟩ | ⟨_, _, _, _, hcontra, _, _⟩
                                · cases hStatic
                                  have hoHalt : o = .halt (.ends (.error .static)) := hoHaltR
                                  constructor
                                  · intro vals hs' hoEq; rw [hoHalt] at hoEq; cases hoEq
                                  · intro out hoEq
                                    rw [hoHalt] at hoEq; cases hoEq
                                    obtain ⟨m, s', w', hst8_m, hexm⟩ := hSufExit hexRawN
                                    refine ⟨.static, ?_, ⟨.static, rfl, .static⟩⟩
                                    rw [hargsEq]
                                    exact .inr ⟨_, sE, w, m, s', w', hent, hst0_4.trans (hst4_8.trans hst8_m), hexm⟩
                                · cases hcontra

end Fe.Link2.SendValue
