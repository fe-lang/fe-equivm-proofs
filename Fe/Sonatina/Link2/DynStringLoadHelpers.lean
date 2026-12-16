import Fe.Sonatina.Link2.DynStringStoreHelpers2

/-!
# Link 2 M5b Phase 2: ABI tail helper soundness for `SolString::load`

Proves:
- `steps_load_deref_u256`
- `roundUpWords_sound` (`core::abi::round_up_words`)
- `memWordAt_sound` (`core::abi::mem_word_at`)
- `fromValidatedAbiTail_sound` (`core::abi::DynString::from_validated_abi_tail`)
- `fromAbiTail_sound` (`core::abi::DynString::from_abi_tail`, valid non-panicking inputs)
-/

namespace Fe.Link2.DynString

open Ethereum Ethereum.EVM Fe Fe.IR Fe.Sem Fe.EVM Fe.Link2 Fe.Link2.Events
open Fe.Sonatina.H (HStmt HInst HTerm HFunc HBlock HModule HSection HEnv BOut FOut
  ExecBody ExecBlocks ExecFunc stepInst stepTerm evalOp bindVals align32 heapBudget)

/-! ## Section 1: Deref load & `roundUpWords_sound` -/

private theorem intTy_u256_subChecked {n : Nat} (hpos : 0 < n) (hn : n < 2 ^ 256) :
    (Fe.Sem.IntTy.mk 256 false).arith (.sub .checked) (n : Int) ((1 : Nat) : Int) = .ok ((n - 1 : Nat) : Int) := by
  simp only [Fe.Sem.IntTy.arith, Fe.Sem.IntTy.checked, Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  rw [ite_eq_left_iff.mpr (fun h => absurd (by constructor <;> omega) h)]
  show Except.ok ((n : Int) - ((1 : Nat) : Int)) = Except.ok ((n - 1 : Nat) : Int)
  congr 1; omega

private theorem intTy_u256_divChecked {k : Nat} (hk : k < 2 ^ 256) :
    (Fe.Sem.IntTy.mk 256 false).arith (.div .checked) (k : Int) ((32 : Nat) : Int) = .ok ((k / 32 : Nat) : Int) := by
  have htd : (k : Int).tdiv ((32 : Nat) : Int) = ((k / 32 : Nat) : Int) := rfl
  have h32nz : (((32 : Nat) : Int) = 0) = False := by decide
  simp only [Fe.Sem.IntTy.arith, h32nz, ↓reduceIte, htd, Fe.Sem.IntTy.checked, Fe.Sem.IntTy.fits,
    Fe.Sem.IntTy.min, Fe.Sem.IntTy.max, Bool.false_eq_true, decide_eq_true_eq]
  rw [ite_eq_left_iff.mpr (fun h => absurd (by constructor <;> omega) h)]
  rfl

private theorem intTy_u256_addChecked {k : Nat} (hk : k + 1 < 2 ^ 256) :
    (Fe.Sem.IntTy.mk 256 false).arith (.add .checked) (k : Int) ((1 : Nat) : Int) = .ok ((k + 1 : Nat) : Int) := by
  simp only [Fe.Sem.IntTy.arith, Fe.Sem.IntTy.checked, Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  rw [ite_eq_left_iff.mpr (fun h => absurd (by constructor <;> omega) h)]
  show Except.ok ((k : Int) + ((1 : Nat) : Int)) = Except.ok ((k + 1 : Nat) : Int)
  congr 1

private theorem intTy_u256_mulChecked {k : Nat} (hk : k * 32 < 2 ^ 256) :
    (Fe.Sem.IntTy.mk 256 false).arith (.mul .checked) (k : Int) ((32 : Nat) : Int) = .ok ((k * 32 : Nat) : Int) := by
  simp only [Fe.Sem.IntTy.arith, Fe.Sem.IntTy.checked, Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  rw [ite_eq_left_iff.mpr (fun h => absurd (by constructor <;> omega) h)]
  show Except.ok ((k : Int) * ((32 : Nat) : Int)) = Except.ok ((k * 32 : Nat) : Int)
  congr 1

theorem steps_load_deref_u256 {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {resV ptrV : ValueId}
    {pl : Fe.IR.Place} {md : ReadMode} {addr : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define resV (.load pl md)⟩)
    (hplB : pl.base = .deref ptrV) (hplP : pl.path = #[])
    (hptrTy : ∃ vi ti pt, fr.body.values[ptrV]? = some vi ∧ P.types[vi.ty]? = some ti ∧ ti.kind = .ptr pt .memory)
    (hplInt : isIntTy P pl.ty 256 false = true)
    (hplMem : (P.types[pl.ty]?.bind (·.memory)).map (·.size) = some 32)
    (hptr : fr.env[ptrV]? = some (some (.ptr addr)))
    (_hmemFit : addr + 32 ≤ w.memory.size)
    (hresV : resV < fr.env.size) :
    let word := Fe.Sem.bytesNat (w.memory.readWithPadding addr 32)
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal resV (.int word)).succ :: rest⟩ s w := by
  intro word
  obtain ⟨viP, tiP, ptP, hviP, htiP, htkP⟩ := hptrTy
  obtain ⟨ti, hti, htk⟩ := isIntTy_spec hplInt
  have hml : ∃ ml, ti.memory = some ml ∧ ml.size = 32 := by
    rw [hti] at hplMem
    cases hm : ti.memory with
    | none => simp [hm] at hplMem
    | some ml => simp [hm] at hplMem; exact ⟨ml, rfl, hplMem⟩
  obtain ⟨ml, hml, hmlSz⟩ := hml
  have hmemRead : ((specHost regionLen creations).memRead addr 32).exec I w =
      some (.ok (w.memory.readWithPadding addr 32, w)) := rfl
  have hs1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.host .memory addr none) ptP [] (.load resV pl.ty)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, hplB, hplP, Frame.value, Frame.valueTy,
      hptr, hviP, typeInfo, htiP, htkP, expectSome_some, pure_bind, Array.toList_empty,
      StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map]
  have hwordLt : Fe.Sem.bytesNat (w.memory.readWithPadding addr 32) < 2 ^ 256 :=
    bytesNat_lt_256 (by rw [readWithPadding_size_of_le w.memory addr 32 _hmemFit])
  have hs2 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.walk (.host .memory addr none) ptP [] (.load resV pl.ty)] } :: rest⟩ s w
      ⟨{ fr with work := [.define resV (.int word)] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, loadRef]
    unfold loadBytes
    simp only [typeInfo, hti, htk, memLayout, hml, hmlSz, bytesRead, expectSome_some,
      Fe.Sem.IntTy.ofPattern, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind,
      List.append_nil,
      StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
      StateT.run_pure, ExceptT.run_pure, Except.map]
    simp only [liftHost, StateT.run, ExceptT.run, ExceptT.mk, Fe.M.exec_map, hmemRead,
      Fe.M.exec_pure, Nat.mod_eq_of_lt hwordLt]
    rfl
  have hs3 : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.define resV (.int word)] } :: rest⟩ s w
      ⟨(fr.setVal resV (.int word)).succ :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      define_eq (fr := { fr with work := _ }) (by simpa using hresV),
      next_eq (fr := ({ fr with work := _ }).setVal resV _) hat.flags hat.block hat.stmt,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
    simp [Frame.setVal, Frame.succ]
  exact .step hs1 (.step hs2 (.single hs3))

theorem roundUpWords_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    {n : Nat}
    (hok : roundUpWordsOk P S.module gU gN = true)
    (hn : n < 2 ^ 64)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    o = .ret [.int 256 (roundUpWords n)] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int (roundUpWords n)) s w := by
  unfold roundUpWordsOk at hok
  split at hok; swap; · cases hok
  rename_i v0 b1 f b hus huf hbn
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vEq0 a0 aEq0 bidZ bidNz hb1B hb1T
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hrest
  obtain ⟨ha0, haEq0, hvEq0, hrest2⟩ := hrest
  subst a0 aEq0
  split at hrest2; swap; · cases hrest2
  rename_i bZ bNz hbZ hbNz
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, and_assoc] at hrest2
  obtain ⟨hbZP, hbZB, hbZT, hbNzP, hbNzB, hrest3⟩ := hrest2
  split at hrest3; swap; · cases hrest3
  rename_i bid4 hbNzT
  split at hrest3; swap; · cases hrest3
  rename_i b4 hb4
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest3
  obtain ⟨hb4P, hrest4⟩ := hrest3
  split at hrest4; swap; · cases hrest4
  rename_i vSub vSubO a0' aSubO bidPanic bid6 hb4B hb4T
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hrest4
  obtain ⟨ha0', haSubO, hvSubNe, hrest5⟩ := hrest4
  subst a0' aSubO
  split at hrest5; swap; · cases hrest5
  rename_i bPan b6 hbPan hb6
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, and_assoc] at hrest5
  obtain ⟨_, hb6P, hrest6⟩ := hrest5
  split at hrest6; swap; · cases hrest6
  rename_i vDz aDz _ bid8 hb6B hb6T
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hrest6
  obtain ⟨haDz, hvDzSub, hrest7⟩ := hrest6
  subst aDz
  split at hrest7; swap; · cases hrest7
  rename_i b8 hb8
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest7
  obtain ⟨hb8P, hrest8⟩ := hrest7
  split at hrest8; swap; · cases hrest8
  rename_i vQ vQO aSub aQO bidPan2 bid9 hb8B hb8T
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hrest8
  obtain ⟨haSub, haQO, hvQNe, _, hrest9⟩ := hrest8
  subst aSub aQO
  split at hrest9; swap; · cases hrest9
  rename_i b9 hb9
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest9
  obtain ⟨hb9P, hrest10⟩ := hrest9
  split at hrest10; swap; · cases hrest10
  rename_i vP1 vP1O aQ aP1O bidPan3 bid10 hb9B hb9T
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hrest10
  obtain ⟨haQ, haP1O, hvP1Ne, _, hrest11⟩ := hrest10
  subst aQ aP1O
  split at hrest11; swap; · cases hrest11
  rename_i b10 hb10
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest11
  obtain ⟨hb10P, hrest12⟩ := hrest11
  split at hrest12; swap; · cases hrest12
  rename_i vM vMO aP1 aMO bidPan4 bid11 hb10B hb10T
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hrest12
  obtain ⟨haP1, haMO, hvMNe, _, hrest13⟩ := hrest12
  subst aP1 aMO
  split at hrest13; swap; · cases hrest13
  rename_i b11 hb11
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, and_assoc] at hrest13
  obtain ⟨hb11P, hb11B, hb11T, hnbOk⟩ := hrest13
  split at hnbOk; swap; · cases hnbOk
  rename_i nb0 nb1 nb2 nb3 hnb0 hnb1 hnb2 hnb3
  simp only [Bool.and_eq_true, Array.isEmpty_iff, and_assoc] at hnbOk
  obtain ⟨hp0, hp1, hp2, hp3, hnb0Ok, hnb1Ok, hnb2Ok, hnb3Ok⟩ := hnbOk
  -- U entry block
  obtain ⟨fU, env0, hfU, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  rw [huf] at hfU; cases hfU
  have henv0 : env0 = ({} : HEnv).insert v0 (.int 256 n) := by
    simp [bindVals] at hbind; obtain ⟨_, h1⟩ := hbind; cases h1; rfl
  subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  obtain ⟨env1, hbv1, hbm2⟩ := hbody_step_ok_ds (vals := [.int 1 (if decide (n = 0) then 1 else 0)]) (st1 := st) hbm1 (by
    simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval,
      ↓reduceIte, beq_self_eq_true]; rfl)
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hbo1 := hbody_nil_eq hbm2; subst hbo1
  have hblksBr := hblocks_br_next_ds (cond := decide (n = 0)) hb1T (by simp [evalOp]) hres1
  -- N entry block
  have hnf : NoFlags b := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : b.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv0Lt : 0 < b.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hEnt := enterSimpleBody1 (host := specHost regionLen creations) (I := I) (s := s) (w := w)
    (v0 := .int n) hbn hsb (fun i _ hi => by simp at hi)
  let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
  have hfr0_0 : fr0.env[0]? = some (some (.int n)) := by simp [fr0, Frame.setVal, frame0, hv0Lt]
  split at hnb0Ok; swap; · cases hnb0Ok
  rename_i sid0 vf f0 sid1 vz cz sid2 veq l0 r0 cnd0 t1 t2 hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb0Ok
  obtain ⟨hvfLt, hvzLt, hveqLt, hnd0, htuF, _, hf0V, hcz, hl0V, hr0V, hcnd0V, ht1B, ht1A, ht2B, ht2A⟩ := hnb0Ok
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd0
  have hSt0 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define vf (.forward f0)⟩, ⟨sid1, .define vz (.const cz)⟩,
        ⟨sid2, .define veq (.binary (.comp .eq) l0 r0)⟩][k]? = some st_k) → nb0.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  have hN0_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hSt0 0 _ rfl, rfl⟩
    (by rw [hf0V]; exact hfr0_0) (by simp [fr0, frame0, hvfLt])
  let fr0_1 := (fr0.setVal vf (.int n)).succ
  have hN0_1 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_1) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 1 _ rfl, rfl⟩
    (by decide : 0 < 2 ^ 256) (sconstInt?_to_is hcz) (by simp [fr0_1, fr0, frame0, hvzLt])
  let fr0_2 := (fr0_1.setVal vz (.int 0)).succ
  have hN0_2 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_2) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 2 _ rfl, rfl⟩
    (by rw [hl0V, succ_setVal_env_ne hnd0.2.1.1]; exact succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hvfLt]))
    (by rw [hr0V]; exact succ_setVal_env_self (fr := fr0_1) (by simp [fr0_1, fr0, frame0, hvzLt]))
    (by rw [hl0V]; exact htuF) (by simp [fr0_2, fr0_1, fr0, frame0, hveqLt])
  have hcmpZ : Fe.Sem.IntTy.compare .eq (n : Int) ((0 : Nat) : Int) = decide (n = 0) := by
    cases n <;> rfl
  rw [hcmpZ] at hN0_2
  let fr0_3 := (fr0_2.setVal veq (.bool (decide (n = 0)))).succ
  have h0_3_0 : fr0_3.env[0]? = some (some (.int n)) := by
    rw [succ_setVal_env_ne hnd0.1.2.2, succ_setVal_env_ne hnd0.1.2.1, succ_setVal_env_ne hnd0.1.1]; exact hfr0_0
  have hSt0End : nb0.statements[3]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  by_cases hn0 : n = 0
  · subst hn0
    simp only [roundUpWords_zero, decide_true, ↓reduceIte] at hblksBr hN0_2 ⊢
    obtain ⟨boZ, hbmZ, hresZ⟩ := hblocks_step_body hbZ hbZP hblksBr
    rw [hbZB] at hbmZ; have hboZ := hbody_nil_eq hbmZ; subst hboZ
    have hoRet : o = .ret [.int 256 0] st := hblocks_ret_vals_ds hbZT (by simp [evalOp]) hresZ
    split at hnb1Ok; swap; · cases hnb1Ok
    rename_i sidZ vz1 cz1 rz1 hss1 htm1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb1Ok
    obtain ⟨hvz1Lt, hcz1, hrz1V⟩ := hnb1Ok
    have hBr1 : StepTo P (specHost regionLen creations) I ⟨fr0_3 :: rest⟩ s w
        ⟨{ fr0_3 with block := 1, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_3) (blk := nb0) (tgtBlk := nb1) (cnd := cnd0) (tT := t1) (tF := t2) (cond := true)
        (rest := rest) (s := s) (w := w)
        hnf (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0]) hSt0End rfl htm0
        (by rw [hcnd0V]; exact succ_setVal_env_self (fr := fr0_2) (by simp [fr0_2, fr0_1, fr0, frame0, hveqLt]))
        (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, ht1B, hnb1]) hp1 (by simp [ht1A])
      simpa [ht1B] using h
    let fr1_0 : Frame := { fr0_3 with block := 1, stmt := 0, work := [] }
    have hN1_0 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr1_0) (blk := nb1) (rest := rest) (s := s) (w := w)
      ⟨hnf, by simp [fr1_0, fr0_3, fr0_2, fr0_1, fr0, frame0, hnb1], by rw [← Array.getElem?_toList, hss1]; rfl, rfl⟩
      (by decide : 0 < 2 ^ 256) (sconstInt?_to_is hcz1) (by simp [fr1_0, fr0_3, fr0_2, fr0_1, fr0, frame0, hvz1Lt])
    refine ⟨hoRet, fr0, s, w, (fr1_0.setVal vz1 (.int 0)).succ, hEnt,
      .step hN0_0 (.step hN0_1 (.step hN0_2 (.step hBr1 (.single hN1_0)))),
      atReturn_some_ds (blk := nb1) (rr := rz1) (hnf) (by simp [fr1_0, fr0_3, fr0_2, fr0_1, fr0, frame0, hnb1])
        (by rw [← Array.getElem?_toList, hss1]; rfl) htm1 rfl (rfl) (rfl)
        (by rw [hrz1V]; exact succ_setVal_env_self (fr := fr1_0) (by simp [fr1_0, fr0_3, fr0_2, fr0_1, fr0, frame0, hvz1Lt]))⟩
  · -- Nonzero (0 < n < 2^64): no overflow anywhere!
    have hpos : 0 < n := by omega
    have hruwEq : roundUpWords n = ((n - 1) / 32 + 1) * 32 := by
      unfold roundUpWords; simp [hn0]
    have hsubLt : n - 1 < 2 ^ 256 := by omega
    have hdivLt : (n - 1) / 32 < 2 ^ 256 := by omega
    have haddLt : (n - 1) / 32 + 1 < 2 ^ 256 := by omega
    have hmulLt : ((n - 1) / 32 + 1) * 32 < 2 ^ 256 := by omega
    simp only [decide_eq_false hn0] at hblksBr hN0_2
    -- U: bNz -> b4 (usubo) -> b6 (32==0) -> b8 (udivo) -> b9 (uaddo) -> b10 (umulo) -> b11 (ret)
    obtain ⟨boNz, hbmNz, hresNz⟩ := hblocks_step_body hbNz hbNzP hblksBr
    rw [hbNzB] at hbmNz; have hboNz := hbody_nil_eq hbmNz; subst hboNz
    have hblks4 := hblocks_jump_next_ds hbNzT hresNz
    obtain ⟨bo4, hbm4, hres4⟩ := hblocks_step_body hb4 hb4P hblks4
    rw [hb4B] at hbm4
    let env4Base : HEnv := (({} : HEnv).insert v0 (.int 256 n)).insert vEq0 (.int 1 0)
    have hEv0_1 : evalOp env4Base (.var v0) = some (.int 256 n) := by
      simp only [env4Base, evalOp, env_get_ne hvEq0, Std.TreeMap.getElem?_insert_self]
    have hsubU : ((((n : Int) - ((1 : Nat) : Int)) % (2 ^ 256 : Int)).toNat) = n - 1 := by omega
    obtain ⟨env4, hbv4, hbm4'⟩ := hbody_step_ok_ds (vals := [.int 256 (n - 1), .int 1 0]) (st1 := st) hbm4 (by
      show stepInst S.ctx I env4Base st _ = _
      simp only [stepInst, evalOp, show env4Base[v0]? = some (.int 256 n) from hEv0_1,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.OvfOp.eval,
        Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.BinOp.eval,
        Fe.Sonatina.wrap, hsubU, show ¬(n < 1) by omega, ↓reduceIte, beq_self_eq_true]; rfl)
    have henv4 := bindVals_two_eq hbv4; subst henv4
    have hbo4 := hbody_nil_eq hbm4'; subst hbo4
    dsimp only at hres4
    have hblks6 := hblocks_br_next_ds (cond := false) hb4T (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hres4
    simp only [Bool.false_eq_true, ↓reduceIte] at hblks6
    obtain ⟨bo6, hbm6, hres6⟩ := hblocks_step_body hb6 hb6P hblks6
    rw [hb6B] at hbm6
    obtain ⟨env6, hbv6, hbm6'⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st) hbm6 (by
      simp only [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, ↓reduceIte]; rfl)
    have henv6 := bindVals_one_eq hbv6; subst henv6
    have hbo6 := hbody_nil_eq hbm6'; subst hbo6
    dsimp only at hres6
    have hblks8 := hblocks_br_next_ds (cond := false) hb6T (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hres6
    simp only [Bool.false_eq_true, ↓reduceIte] at hblks8
    obtain ⟨bo8, hbm8, hres8⟩ := hblocks_step_body hb8 hb8P hblks8
    rw [hb8B] at hbm8
    let env8Base : HEnv := (((env4Base.insert vSub (.int 256 (n - 1))).insert vSubO (.int 1 0)).insert vDz (.int 1 0))
    have hEvSub : evalOp env8Base (.var vSub) = some (.int 256 (n - 1)) := by
      simp only [env8Base, evalOp, env_get_ne hvDzSub, env_get_ne hvSubNe.symm, Std.TreeMap.getElem?_insert_self]
    have hdivInt : (((((n - 1) / 32 : Nat) : Int) % (2 ^ 256 : Int)).toNat) = (n - 1) / 32 := by omega
    obtain ⟨env8, hbv8, hbm8'⟩ := hbody_step_ok_ds (vals := [.int 256 ((n - 1) / 32), .int 1 0]) (st1 := st) hbm8 (by
      show stepInst S.ctx I env8Base st _ = _
      simp only [stepInst, evalOp, show env8Base[vSub]? = some (.int 256 (n - 1)) from hEvSub,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, 
        ↓reduceIte]; rfl)
    have henv8 := bindVals_two_eq hbv8; subst henv8
    have hbo8 := hbody_nil_eq hbm8'; subst hbo8
    dsimp only at hres8
    have hblks9 := hblocks_br_next_ds (cond := false) hb8T (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hres8
    simp only [Bool.false_eq_true, ↓reduceIte] at hblks9
    obtain ⟨bo9, hbm9, hres9⟩ := hblocks_step_body hb9 hb9P hblks9
    rw [hb9B] at hbm9
    have haddInt : ((((((n - 1) / 32 : Nat) : Int) + ((1 : Nat) : Int)) % (2 ^ 256 : Int)).toNat) = (n - 1) / 32 + 1 := by omega
    obtain ⟨env9, hbv9, hbm9'⟩ := hbody_step_ok_ds (vals := [.int 256 ((n - 1) / 32 + 1), .int 1 0]) (st1 := st) hbm9 (by
      simp only [stepInst, evalOp, env_get_ne hvQNe.symm, Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, Fe.Sonatina.OvfOp.eval, Fe.Sonatina.H.binVal,
        Fe.Sonatina.BinOp.generic, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap,
        haddInt, show ¬(2 ^ 256 ≤ (n - 1) / 32 + 1) by omega, ↓reduceIte]; rfl)
    have henv9 := bindVals_two_eq hbv9; subst henv9
    have hbo9 := hbody_nil_eq hbm9'; subst hbo9
    dsimp only at hres9
    have hblks10 := hblocks_br_next_ds (cond := false) hb9T (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hres9
    simp only [Bool.false_eq_true, ↓reduceIte] at hblks10
    obtain ⟨bo10, hbm10, hres10⟩ := hblocks_step_body hb10 hb10P hblks10
    rw [hb10B] at hbm10
    have hmulInt : ((((((n - 1) / 32 + 1 : Nat) : Int) * ((32 : Nat) : Int)) % (2 ^ 256 : Int)).toNat) = ((n - 1) / 32 + 1) * 32 := by omega
    obtain ⟨env10, hbv10, hbm10'⟩ := hbody_step_ok_ds (vals := [.int 256 (((n - 1) / 32 + 1) * 32), .int 1 0]) (st1 := st) hbm10 (by
      simp only [stepInst, evalOp, env_get_ne hvP1Ne.symm, Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, Fe.Sonatina.OvfOp.eval, Fe.Sonatina.wrap,
        hmulInt, show ¬(2 ^ 256 ≤ ((n - 1) / 32 + 1) * 32) by omega, beq_self_eq_true, ↓reduceIte]; rfl)
    have henv10 := bindVals_two_eq hbv10; subst henv10
    have hbo10 := hbody_nil_eq hbm10'; subst hbo10
    dsimp only at hres10
    have hblks11 := hblocks_br_next_ds (cond := false) hb10T (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hres10
    simp only [Bool.false_eq_true, ↓reduceIte] at hblks11
    obtain ⟨bo11, hbm11, hres11⟩ := hblocks_step_body hb11 hb11P hblks11
    rw [hb11B] at hbm11; have hbo11 := hbody_nil_eq hbm11; subst hbo11
    dsimp only at hres11
    have hoRet : o = .ret [.int 256 (roundUpWords n)] st := by
      rw [hruwEq]
      exact hblocks_ret_vals_ds hb11T (by simp only [List.mapM_cons, List.mapM_nil, evalOp, env_get_ne hvMNe.symm, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl) hres11
    -- N: branch -> nb2 -> goto nb3 -> checked sub, div, add, mul -> roundUpWords n
    split at hnb2Ok; swap; · cases hnb2Ok
    rename_i sid2_0 vu cu sid2_1 vuf fu t3 hss2 htm2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb2Ok
    obtain ⟨hvuLt, hvufLt, hnd2, hcu, hfuV, ht3B, ht3A⟩ := hnb2Ok
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd2
    split at hnb3Ok; swap; · cases hnb3Ok
    rename_i sid3_0 vf0 f03 sid3_1 v1a c1 sid3_2 vsub l1 r1 sid3_3 v32a c32 sid3_4 vdiv l2 r2
      sid3_5 v1b c1b sid3_6 vadd l3 r3 sid3_7 v32b c32b sid3_8 vres l4 r4 rr3 hss3 htm3
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb3Ok
    obtain ⟨hvf0Lt, hv1aLt, hvsubLt, hv32aLt, hvdivLt, hv1bLt, hvaddLt, hv32bLt, hvresLt, hnd3,
      htuF03, _, htuSub, _, htuDiv, _, htuAdd, _,
      hf03V, hc1, hl1V, hr1V, hc32, hl2V, hr2V, hc1b, hl3V, hr3V, hc32b, hl4V, hr4V, hrr3V⟩ := hnb3Ok
    have hBr2 : StepTo P (specHost regionLen creations) I ⟨fr0_3 :: rest⟩ s w
        ⟨{ fr0_3 with block := 2, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_3) (blk := nb0) (tgtBlk := nb2) (cnd := cnd0) (tT := t1) (tF := t2) (cond := false)
        (rest := rest) (s := s) (w := w)
        hnf (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0]) hSt0End rfl htm0
        (by rw [hcnd0V]; simpa [fr0_3, decide_eq_false hn0] using succ_setVal_env_self (fr := fr0_2) (by simp [fr0_2, fr0_1, fr0, frame0, hveqLt]))
        (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, ht2B, hnb2]) hp2 (by simp [ht2A])
      simpa [ht2B] using h
    let fr2_0 : Frame := { fr0_3 with block := 2, stmt := 0, work := [] }
    have hN2_0 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_0) (blk := nb2) (rest := rest) (s := s) (w := w)
      ⟨hnf, by simp [fr2_0, fr0_3, fr0_2, fr0_1, fr0, frame0, hnb2], by rw [← Array.getElem?_toList, hss2]; rfl, rfl⟩
      hcu (by simp [fr2_0, fr0_3, fr0_2, fr0_1, fr0, frame0, hvuLt])
    let fr2_1 := (fr2_0.setVal vu unitValue).succ
    have hN2_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_1) (blk := nb2) (rest := rest) (s := s) (w := w)
      ⟨hnf, by simp [fr2_1, fr2_0, fr0_3, fr0_2, fr0_1, fr0, frame0, hnb2], by rw [← Array.getElem?_toList, hss2]; rfl, rfl⟩
      (by rw [hfuV]; exact succ_setVal_env_self (fr := fr2_0) (by simp [fr2_0, fr0_3, fr0_2, fr0_1, fr0, frame0, hvuLt]))
      (by simp [fr2_1, fr2_0, fr0_3, fr0_2, fr0_1, fr0, frame0, hvufLt])
    let fr2_2 := (fr2_1.setVal vuf unitValue).succ
    have hG3 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr2_2) (blk := nb2) (tgtBlk := nb3) (tgt := t3)
      (rest := rest) (s := s) (w := w)
      hnf (by simp [fr2_2, fr2_1, fr2_0, fr0_3, fr0_2, fr0_1, fr0, frame0, hnb2])
      (by rw [← Array.getElem?_toList, hss2]; rfl) rfl htm2
      (by simp [fr2_2, fr2_1, fr2_0, fr0_3, fr0_2, fr0_1, fr0, frame0, ht3B, hnb3]) hp3 ht3A
    let fr3_0_raw : Frame := { fr2_2 with block := t3.block, stmt := 0, work := [] }
    obtain ⟨fr3_0, hfr3_0Eq, h30F, h30B, h30Blk, h30St, h30W, h30Pend, _, h30Sz, h30Env, h30Sess, h30Bor, _⟩ :=
      frame_seal_ds (fr := fr3_0_raw) (f := gN) (b := b) (blk := 3) (st := 0) (rs := fr3_0_raw.roots) (n := b.values.size)
        rfl rfl ht3B rfl rfl rfl rfl (by simp [fr3_0_raw, fr2_2, fr2_1, fr2_0, fr0_3, fr0_2, fr0_1, fr0, frame0])
    have h30_0 : fr3_0.env[0]? = some (some (.int n)) := by
      rw [h30Env, succ_setVal_env_ne hnd2.1.2, succ_setVal_env_ne hnd2.1.1]; exact h0_3_0
    -- Step nb3: 9 statements (seal at stmt 4)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd3
    have hSt3 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid3_0, .define vf0 (.forward f03)⟩, ⟨sid3_1, .define v1a (.const c1)⟩,
          ⟨sid3_2, .define vsub (.binary (.sub .checked) l1 r1)⟩, ⟨sid3_3, .define v32a (.const c32)⟩,
          ⟨sid3_4, .define vdiv (.binary (.div .checked) l2 r2)⟩, ⟨sid3_5, .define v1b (.const c1b)⟩,
          ⟨sid3_6, .define vadd (.binary (.add .checked) l3 r3)⟩, ⟨sid3_7, .define v32b (.const c32b)⟩,
          ⟨sid3_8, .define vres (.binary (.mul .checked) l4 r4)⟩][k]? = some st_k) → nb3.statements[k]? = some st_k := by
      intro k st_k hk; rw [← Array.getElem?_toList, hss3]; exact hk
    have hN3_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr3_0) (rest := rest) (s := s) (w := w)
      ⟨h30B ▸ hnf, by rw [h30B, h30Blk]; exact hnb3, by rw [h30St]; exact hSt3 0 _ rfl, h30W⟩
      (by rw [hf03V]; exact h30_0) (by rw [h30Sz]; exact hvf0Lt)
    let fr3_1 := (fr3_0.setVal vf0 (.int n)).succ
    have hN3_1 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr3_1) (rest := rest) (s := s) (w := w)
      ⟨h30B ▸ hnf, by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h30B, h30Blk]; exact hnb3,
       by show nb3.statements[fr3_0.stmt + 1]? = _; rw [h30St]; exact hSt3 1 _ rfl, rfl⟩
      (by decide : 1 < 2 ^ 256) (sconstInt?_to_is hc1) (by rw [succ_setVal_env_size, h30Sz]; exact hv1aLt)
    let fr3_2 := (fr3_1.setVal v1a (.int 1)).succ
    have hN3_2 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr3_2) (res := .int ((n - 1 : Nat) : Int)) (rest := rest) (s := s) (w := w)
      ⟨h30B ▸ hnf, by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h30B, h30Blk]; exact hnb3,
       by show nb3.statements[fr3_0.stmt + 1 + 1]? = _; rw [h30St]; exact hSt3 2 _ rfl, rfl⟩
      (by rw [hl1V, succ_setVal_env_ne hnd3.2.1.1]; exact succ_setVal_env_self (fr := fr3_0) (by rw [h30Sz]; exact hvf0Lt))
      (by rw [hr1V]; exact succ_setVal_env_self (fr := fr3_1) (by rw [succ_setVal_env_size, h30Sz]; exact hv1aLt))
      (by show isU256Val P fr3_0.body l1.value = true; rw [h30B, hl1V]; exact htuF03)
      (by
        obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuF03
        have hvb : fr3_2.body.values[l1.value]! = vi := by
          show fr3_0.body.values[l1.value]! = vi; rw [h30B, hl1V]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
          simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
          exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
        have hti' : isIntTy P vi.ty 256 false = true := by unfold isIntTy; simp [hti, htk]
        rw [hvb]; unfold binaryValue; dsimp only
        rw [intTyOf_u256 hti']
        simp only [pure_bind, intTy_u256_subChecked hpos (by omega), liftOp, map_pure])
      (by rw [succ_setVal_env_size, succ_setVal_env_size, h30Sz]; exact hvsubLt)
    let fr3_3 := (fr3_2.setVal vsub (.int ((n - 1 : Nat) : Int))).succ
    have hN3_3 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr3_3) (rest := rest) (s := s) (w := w)
      ⟨h30B ▸ hnf, by show fr3_0.body.blocks[fr3_0.block]? = _; rw [h30B, h30Blk]; exact hnb3,
       by show nb3.statements[fr3_0.stmt + 1 + 1 + 1]? = _; rw [h30St]; exact hSt3 3 _ rfl, rfl⟩
      (by decide : 32 < 2 ^ 256) (sconstInt?_to_is hc32) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h30Sz]; exact hv32aLt)
    let fr3_4_raw := (fr3_3.setVal v32a (.int 32)).succ
    obtain ⟨fr3_4, hfr3_4Eq, h34F, h34B, h34Blk, h34St, h34W, _, _, h34Sz, h34Env, h34Sess, h34Bor, _⟩ :=
      frame_seal_ds (fr := fr3_4_raw) (f := gN) (b := b) (blk := 3) (st := 4) (rs := fr3_4_raw.roots) (n := b.values.size)
        h30F h30B h30Blk (by show fr3_0.stmt + 1 + 1 + 1 + 1 = 4; omega) rfl h30Pend rfl
        (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h30Sz])
    have h34_sub : fr3_4.env[vsub]? = some (some (.int ((n - 1 : Nat) : Int))) := by
      rw [h34Env, succ_setVal_env_ne hnd3.2.2.2.1.1]
      exact succ_setVal_env_self (fr := fr3_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h30Sz]; exact hvsubLt)
    have h34_32a : fr3_4.env[v32a]? = some (some (.int 32)) := by
      rw [h34Env]; exact succ_setVal_env_self (fr := fr3_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h30Sz]; exact hv32aLt)
    have hN3_4 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr3_4) (res := .int (((n - 1) / 32 : Nat) : Int)) (rest := rest) (s := s) (w := w)
      ⟨h34B ▸ hnf, by rw [h34B, h34Blk]; exact hnb3, by rw [h34St]; exact hSt3 4 _ rfl, h34W⟩
      (by rw [hl2V]; exact h34_sub) (by rw [hr2V]; exact h34_32a)
      (by rw [h34B, hl2V]; exact htuSub)
      (by
        obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuSub
        have hvb : fr3_4.body.values[l2.value]! = vi := by
          rw [h34B, hl2V]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
          simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
          exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
        have hti' : isIntTy P vi.ty 256 false = true := by unfold isIntTy; simp [hti, htk]
        rw [hvb]; unfold binaryValue; dsimp only
        rw [intTyOf_u256 hti']
        simp only [pure_bind, intTy_u256_divChecked (k := n - 1) (by omega), liftOp, map_pure])
      (by rw [h34Sz]; exact hvdivLt)
    let fr3_5 := (fr3_4.setVal vdiv (.int (((n - 1) / 32 : Nat) : Int))).succ
    have hN3_5 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr3_5) (rest := rest) (s := s) (w := w)
      ⟨h34B ▸ hnf, by show fr3_4.body.blocks[fr3_4.block]? = _; rw [h34B, h34Blk]; exact hnb3,
       by show nb3.statements[fr3_4.stmt + 1]? = _; rw [h34St]; exact hSt3 5 _ rfl, rfl⟩
      (by decide : 1 < 2 ^ 256) (sconstInt?_to_is hc1b) (by rw [succ_setVal_env_size, h34Sz]; exact hv1bLt)
    let fr3_6 := (fr3_5.setVal v1b (.int 1)).succ
    have hN3_6 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr3_6) (res := .int (((n - 1) / 32 + 1 : Nat) : Int)) (rest := rest) (s := s) (w := w)
      ⟨h34B ▸ hnf, by show fr3_4.body.blocks[fr3_4.block]? = _; rw [h34B, h34Blk]; exact hnb3,
       by show nb3.statements[fr3_4.stmt + 1 + 1]? = _; rw [h34St]; exact hSt3 6 _ rfl, rfl⟩
      (by rw [hl3V, succ_setVal_env_ne hnd3.2.2.2.2.2.1.1]; exact succ_setVal_env_self (fr := fr3_4) (by rw [h34Sz]; exact hvdivLt))
      (by rw [hr3V]; exact succ_setVal_env_self (fr := fr3_5) (by rw [succ_setVal_env_size, h34Sz]; exact hv1bLt))
      (by show isU256Val P fr3_4.body l3.value = true; rw [h34B, hl3V]; exact htuDiv)
      (by
        obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuDiv
        have hvb : fr3_6.body.values[l3.value]! = vi := by
          show fr3_4.body.values[l3.value]! = vi; rw [h34B, hl3V]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
          simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
          exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
        have hti' : isIntTy P vi.ty 256 false = true := by unfold isIntTy; simp [hti, htk]
        rw [hvb]; unfold binaryValue; dsimp only
        rw [intTyOf_u256 hti']
        simp only [pure_bind, intTy_u256_addChecked (k := (n - 1) / 32) (by omega), liftOp, map_pure])
      (by rw [succ_setVal_env_size, succ_setVal_env_size, h34Sz]; exact hvaddLt)
    let fr3_7 := (fr3_6.setVal vadd (.int (((n - 1) / 32 + 1 : Nat) : Int))).succ
    have hN3_7 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr3_7) (rest := rest) (s := s) (w := w)
      ⟨h34B ▸ hnf, by show fr3_4.body.blocks[fr3_4.block]? = _; rw [h34B, h34Blk]; exact hnb3,
       by show nb3.statements[fr3_4.stmt + 1 + 1 + 1]? = _; rw [h34St]; exact hSt3 7 _ rfl, rfl⟩
      (by decide : 32 < 2 ^ 256) (sconstInt?_to_is hc32b) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h34Sz]; exact hv32bLt)
    let fr3_8 := (fr3_7.setVal v32b (.int 32)).succ
    have hN3_8 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr3_8) (res := .int (roundUpWords n)) (rest := rest) (s := s) (w := w)
      ⟨h34B ▸ hnf, by show fr3_4.body.blocks[fr3_4.block]? = _; rw [h34B, h34Blk]; exact hnb3,
       by show nb3.statements[fr3_4.stmt + 1 + 1 + 1 + 1]? = _; rw [h34St]; exact hSt3 8 _ rfl, rfl⟩
      (by rw [hl4V, succ_setVal_env_ne hnd3.2.2.2.2.2.2.2.1.1]; exact succ_setVal_env_self (fr := fr3_6) (by rw [succ_setVal_env_size, succ_setVal_env_size, h34Sz]; exact hvaddLt))
      (by rw [hr4V]; exact succ_setVal_env_self (fr := fr3_7) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h34Sz]; exact hv32bLt))
      (by show isU256Val P fr3_4.body l4.value = true; rw [h34B, hl4V]; exact htuAdd)
      (by
        obtain ⟨vi, _, hvi, hti, htk⟩ := isU256Val_spec htuAdd
        have hvb : fr3_8.body.values[l4.value]! = vi := by
          show fr3_4.body.values[l4.value]! = vi; rw [h34B, hl4V]; have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
          simp only [Array.getElem!_eq_getD, Array.getD, hlt, ↓reduceDIte]
          exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
        have hti' : isIntTy P vi.ty 256 false = true := by unfold isIntTy; simp [hti, htk]
        rw [hvb]; unfold binaryValue; dsimp only
        rw [intTyOf_u256 hti']
        simp only [pure_bind, intTy_u256_mulChecked (k := (n - 1) / 32 + 1) (by omega), ← hruwEq, liftOp, map_pure])
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h34Sz]; exact hvresLt)
    have hSt3End : nb3.statements[9]? = none := by rw [← Array.getElem?_toList, hss3]; rfl
    have hN0_2' : StepTo P (specHost regionLen creations) I ⟨fr0_2 :: rest⟩ s w ⟨fr0_3 :: rest⟩ s w := by
      simpa [fr0_3, decide_eq_false hn0] using hN0_2
    have hN0to30 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr3_0 :: rest⟩ s w := by
      rw [← hfr3_0Eq]; exact .step hN0_0 (.step hN0_1 (.step hN0_2' (.step hBr2 (.step hN2_0 (.step hN2_1 (.single hG3))))))
    have hN30to34 : Steps P (specHost regionLen creations) I ⟨fr3_0 :: rest⟩ s w ⟨fr3_4 :: rest⟩ s w := by
      rw [← hfr3_4Eq]; exact .step hN3_0 (.step hN3_1 (.step hN3_2 (.single hN3_3)))
    refine ⟨hoRet, fr0, s, w, (fr3_8.setVal vres (.int (roundUpWords n))).succ, hEnt,
      hN0to30.trans (hN30to34.trans (.step hN3_4 (.step hN3_5 (.step hN3_6 (.step hN3_7 (.single hN3_8)))))), ?_⟩
    exact atReturn_some_ds (blk := nb3) (rr := rr3)
      (by simp only [fr3_8, fr3_7, fr3_6, fr3_5, Frame.setVal, Frame.succ, h34B]; exact hnf)
      (by simp only [fr3_8, fr3_7, fr3_6, fr3_5, Frame.setVal, Frame.succ, h34B, h34Blk]; exact hnb3)
      (by simp only [fr3_8, fr3_7, fr3_6, fr3_5, Frame.setVal, Frame.succ, h34St]; exact hSt3End)
      htm3 rfl
      (by simp only [fr3_8, fr3_7, fr3_6, fr3_5, Frame.setVal, Frame.succ, h34Sess, fr3_4_raw, fr3_3, fr3_2, fr3_1, h30Sess, fr3_0_raw, fr2_2, fr2_1, fr2_0, fr0_3, fr0_2, fr0_1, fr0, frame0])
      (by simp only [fr3_8, fr3_7, fr3_6, fr3_5, Frame.setVal, Frame.succ, h34Bor, fr3_4_raw, fr3_3, fr3_2, fr3_1, h30Bor, fr3_0_raw, fr2_2, fr2_1, fr2_0, fr0_3, fr0_2, fr0_1, fr0, frame0])
      (by rw [hrr3V]; exact succ_setVal_env_self (fr := fr3_8) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h34Sz]; exact hvresLt))

/-! ## Section 2: `memWordAt_sound`, `fromValidatedAbiTail_sound`, `fromAbiTail_sound` -/

theorem memWordAt_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {baseOff off : Nat} {rest : List Frame}
    (hok : memWordAtOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hfit : baseOff + off + 32 ≤ e.len)
    (hwr : ∀ j < 32, Written G e.block (baseOff + off + j))
    (hoff : off < 2 ^ 256)
    (hrun : ExecFunc S I gU [.ptr e.block baseOff, .int 256 off] st o) :
    let word := Fe.Sem.bytesNat (w.memory.readWithPadding (e.addr + (baseOff + off)) 32)
    o = .ret [.int 256 word] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ptr (e.addr + baseOff), .int off] #[] rest s w
      (.int word) s w := by
  intro word
  obtain ⟨_, hmemHi⟩ := hrel.heap.inMem e he
  have hmemLt := hrel.heap.memLt
  have hU256 : UInt256.size = 2 ^ 256 := rfl
  unfold memWordAtOk at hok
  split at hok; swap; · cases hok
  rename_i vPtr vOff b1 b hus hbn
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hok
  obtain ⟨hsb, _, hvPtrOff, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vOffU wtuU aOff vAddr aPtr aOffU vCast castU aAddr vVal aCast rVal nb0 hb1B hb1T hnb0
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff, and_assoc] at hrest
  obtain ⟨haOff, haPtr, haOffU, haAddr, haCast, hrVal, hvOffUPtr, _, hnb0Ok⟩ := hrest
  subst aOff aPtr aOffU aAddr aCast rVal
  split at hnb0Ok; swap; · cases hnb0Ok
  rename_i sid0 vOffN csW wtuN aW eW sid1 vAddrN csO offN aO eO sid2 vCastN csC castN aC eC
    sid3 vLdN pl md sid4 vBeN csB beN aB eB rr hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb0Ok
  obtain ⟨hvOffNLt, hvAddrNLt, hvCastNLt, hvLdNLt, hvBeNLt, hnd0, hplInt, hplMem,
    haW, hoffNOk, haO, haC, hplB, hplP, hcastTyOk, hbeOk, haB, hrrV, hwtuOk, hcastOk⟩ := hnb0Ok
  -- U side
  obtain ⟨fU, env0, _, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 := bindVals_two_eq hbind; subst henv0
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  obtain ⟨oW, hcW, hbm2⟩ := hbody_call_out_ds (vs := [.int 256 off]) hbm1 (by
    simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
  have ⟨hoW, _⟩ := wordToUsize_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s) (w := w) (rest := []) hwtuOk hoff hcW
  subst hoW
  obtain ⟨env1, hbv1, hbm3⟩ := hbm2
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hboLt : baseOff + off < 2 ^ 256 := by omega
  obtain ⟨env2, hbv2, hbm4⟩ := hbody_step_ok_ds (vals := [.ptr e.block (baseOff + off)]) (st1 := st) hbm3 (by
    simp only [stepInst, evalOp, env_get_ne hvOffUPtr, env_get_ne hvPtrOff.symm, Std.TreeMap.getElem?_insert_self,
      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.ptrBin, Nat.mod_eq_of_lt hboLt,
      Option.getD_some, ↓reduceIte]; rfl)
  have henv2 := bindVals_one_eq hbv2; subst henv2
  obtain ⟨oC, hcC, hbm5⟩ := hbody_call_out_ds (vs := [.ptr e.block (baseOff + off)]) hbm4 (by
    simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
  have ⟨hoC, _⟩ := castPtr_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s) (w := w) (rest := []) (addr := e.addr + (baseOff + off)) hcastOk hcC
  subst hoC
  obtain ⟨env3, hbv3, hbm6⟩ := hbm5
  have henv3 := bindVals_one_eq hbv3; subst henv3
  let envM : HEnv := (((((({} : HEnv).insert vPtr (.ptr e.block baseOff)).insert vOff (.int 256 off)).insert
    vOffU (.int 256 off)).insert vAddr (.ptr e.block (baseOff + off))).insert vCast (.ptr e.block (baseOff + off)))
  have hml : stepInst S.ctx I envM st (.base (.mload (.var vCast) (.int 256))) = .ok [.int 256 word] st :=
    StRel.mloadWord_stepInst (c := S.ctx) (I := I) hrel he rfl hfit hwr
      (by simp only [envM, evalOp, Std.TreeMap.getElem?_insert_self])
  obtain ⟨env4, hbv4, hbm7⟩ := hbody_step_ok_ds hbm6 hml
  have henv4 := bindVals_one_eq hbv4; subst henv4
  have hbo1 := hbody_nil_eq hbm7; subst hbo1
  dsimp only at hres1
  have hoRet : o = .ret [.int 256 word] st := hblocks_ret_vals_ds hb1T (by simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl) hres1
  -- N side
  have hnf : NoFlags b := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : b.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv1Lt : 1 < b.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hEnt := enterSimpleBody2 (host := specHost regionLen creations) (I := I) (s := s) (w := w)
    (v0 := .ptr (e.addr + baseOff)) (v1 := .int off) hbn hsb (fun i _ hi => by simp at hi)
  let fr0 := ((frame0 gN b #[] s.cells.size).setVal 0 (.ptr (e.addr + baseOff))).setVal 1 (.int off)
  have hfr0_0 : fr0.env[0]? = some (some (.ptr (e.addr + baseOff))) := by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]
  have hfr0_1 : fr0.env[1]? = some (some (.int off)) := by simp [fr0, Frame.setVal, frame0, hv1Lt]
  have hSt0 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define vOffN (.call csW wtuN aW eW)⟩, ⟨sid1, .define vAddrN (.call csO offN aO eO)⟩,
        ⟨sid2, .define vCastN (.call csC castN aC eC)⟩, ⟨sid3, .define vLdN (.load pl md)⟩,
        ⟨sid4, .define vBeN (.call csB beN aB eB)⟩][k]? = some st_k) → nb0.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd0
  obtain ⟨heW, hmaW⟩ := mapM_args_1_ds (fr := fr0) haW hfr0_1
  subst heW
  have hwtuB : (bodyOf P wtuN).isSome = true := by unfold wordToUsizeOk at hwtuOk; simp only [Bool.and_eq_true] at hwtuOk; cases h : bodyOf P wtuN <;> simp [h] at hwtuOk ⊢
  have hWRet := (wordToUsize_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s) (w := w) (rest := { fr0 with work := [], pending := some ⟨.define vOffN, #[]⟩ } :: rest)
    hwtuOk hoff hcW).2
  have hN0 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w
      ⟨(fr0.setVal vOffN (.int off)).succ :: rest⟩ s w :=
    steps_call_body_define ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hSt0 0 _ rfl, rfl⟩
      hmaW hwtuB (by simp [fr0, frame0, hvOffNLt]) rfl hWRet
  let fr1 := (fr0.setVal vOffN (.int off)).succ
  obtain ⟨heO, hmaO⟩ := mapM_args_2_ds (fr := fr1) haO
    (by rw [succ_setVal_env_ne hnd0.1.2.1]; exact hfr0_0)
    (succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hvOffNLt]))
  subst heO
  have haddrEq : (e.addr + baseOff + off) % 2 ^ 256 = e.addr + (baseOff + off) := by
    rw [Nat.add_assoc]; exact Nat.mod_eq_of_lt (by omega)
  have hN1 : Steps P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w
      ⟨(fr1.setVal vAddrN (.ptr (e.addr + (baseOff + off)))).succ :: rest⟩ s w := by
    have h := step_call_ptrOffsetBytes_ds (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (fr := fr1) (rest := rest) (s := s) (w := w)
      ⟨hnf, by simp [fr1, fr0, frame0, hbEnt, hnb0], hSt0 1 _ rfl, rfl⟩
      hmaO hoffNOk (by omega) hoff (by simp [fr1, fr0, frame0, hvAddrNLt])
    rw [haddrEq] at h; exact h
  let fr2 := (fr1.setVal vAddrN (.ptr (e.addr + (baseOff + off)))).succ
  obtain ⟨heC, hmaC⟩ := mapM_args_1_ds (fr := fr2) haC (succ_setVal_env_self (fr := fr1) (by simp [fr1, fr0, frame0, hvAddrNLt]))
  subst heC
  have hcastB : (bodyOf P castN).isSome = true := by unfold castPtrOk at hcastOk; simp only [Bool.and_eq_true] at hcastOk; cases h : bodyOf P castN <;> simp [h] at hcastOk ⊢
  have hCRet := (castPtr_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s) (w := w) (rest := { fr2 with work := [], pending := some ⟨.define vCastN, #[]⟩ } :: rest)
    (addr := e.addr + (baseOff + off)) hcastOk hcC).2
  have hN2 : Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s w
      ⟨(fr2.setVal vCastN (.ptr (e.addr + (baseOff + off)))).succ :: rest⟩ s w :=
    steps_call_body_define ⟨hnf, by simp [fr2, fr1, fr0, frame0, hbEnt, hnb0], hSt0 2 _ rfl, rfl⟩
      hmaC hcastB (by simp [fr2, fr1, fr0, frame0, hvCastNLt]) rfl hCRet
  let fr3 := (fr2.setVal vCastN (.ptr (e.addr + (baseOff + off)))).succ
  have hptrTy : ∃ vi ti pt, fr3.body.values[vCastN]? = some vi ∧ P.types[vi.ty]? = some ti ∧ ti.kind = .ptr pt .memory := by
    cases hvi : b.values[vCastN]? with
    | none => simp [hvi] at hcastTyOk
    | some vi =>
      cases hti : P.types[vi.ty]? with
      | none => simp [hvi, hti] at hcastTyOk
      | some ti =>
        cases htk : ti.kind with
        | ptr pt sp =>
          cases sp with
          | memory => exact ⟨vi, ti, pt, hvi, hti, htk⟩
          | _ => simp [hvi, hti, htk] at hcastTyOk
        | _ => simp [hvi, hti, htk] at hcastTyOk
  have hplBEq : pl.base = .deref vCastN := by
    cases h : pl.base with
    | deref v => simp [h, BEq.beq, instBEqPlaceBase.beq] at hplB; exact congrArg PlaceBase.deref hplB
    | root _ => simp [h, BEq.beq, instBEqPlaceBase.beq] at hplB
    | capabilityTarget _ => simp [h, BEq.beq, instBEqPlaceBase.beq] at hplB
  have hN3 : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s w
      ⟨(fr3.setVal vLdN (.int word)).succ :: rest⟩ s w :=
    steps_load_deref_u256 ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0], hSt0 3 _ rfl, rfl⟩
      hplBEq hplP hptrTy hplInt hplMem (succ_setVal_env_self (fr := fr2) (by simp [fr2, fr1, fr0, frame0, hvCastNLt]))
      (by omega) (by simp [fr3, fr2, fr1, fr0, frame0, hvLdNLt])
  let fr4 := (fr3.setVal vLdN (.int word)).succ
  obtain ⟨heB, hmaB⟩ := mapM_args_1_ds (fr := fr4) haB (succ_setVal_env_self (fr := fr3) (by simp [fr3, fr2, fr1, fr0, frame0, hvLdNLt]))
  subst heB
  have hN4 : Steps P (specHost regionLen creations) I ⟨fr4 :: rest⟩ s w
      ⟨(fr4.setVal vBeN (.int word)).succ :: rest⟩ s w :=
    step_call_fromBeU256_ds ⟨hnf, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0], hSt0 4 _ rfl, rfl⟩
      hmaB hbeOk (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hvBeNLt])
  have hStEnd : nb0.statements[5]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  refine ⟨hoRet, fr0, s, w, (fr4.setVal vBeN (.int word)).succ, hEnt,
    hN0.trans (hN1.trans (hN2.trans (hN3.trans hN4))),
    atReturn_some_ds (blk := nb0) (rr := rr) (hnf) (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0])
      (hStEnd) htm0 rfl (rfl) (rfl)
      (by rw [hrrV]; exact succ_setVal_env_self (fr := fr4) (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hvBeNLt]))⟩

theorem fromValidatedAbiTail_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    {blk baseOff addr len enc : Nat}
    (hok : fromValidatedAbiTailOk P S.module gU gN = true)
    (hbaseOff : baseOff < 2 ^ 256) (hlen : len < 2 ^ 256) (henc : enc < 2 ^ 256)
    (hrun : ExecFunc S I gU [.ptr blk baseOff, .int 256 len, .int 256 enc] st o) :
    o = .ret [.agg [.ptr blk baseOff, .int 256 len, .int 256 enc]] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ptr addr, .int len, .int enc] #[] rest s w
      (.agg #[.ptr addr, .int len, .int enc]) s w := by
  unfold fromValidatedAbiTailOk at hok
  split at hok; swap; · cases hok
  rename_i vPtr vLen vEnc b1 b hus hbn
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hsb, _, hndU, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vAgg aggTy aggTy' a0 a1 a2 rAgg nb0 hb1B hb1T hnb0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hrest
  obtain ⟨htri, haggEq, ha0, ha1, ha2, hrAgg, _, hnb0Ok⟩ := hrest
  subst haggEq a0 a1 a2 rAgg
  split at hnb0Ok; swap; · cases hnb0Ok
  rename_i sid0 f0 o0 sid1 f1 o1 sid2 f2 o2 sid3 vRes resTy flds rr hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb0Ok
  obtain ⟨hf0Lt, hf1Lt, hf2Lt, hvResLt, hnd0, ho0V, ho1V, ho2V, hfldsV, hrrV⟩ := hnb0Ok
  -- U side
  obtain ⟨sName, rfl, hlu⟩ := isTripleI256Struct_spec htri
  obtain ⟨fU, env0, _, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have henv0 := bindVals_three_eq hbind; subst henv0
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndU
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  obtain ⟨env1, hbv1, hbm2⟩ := hbody_step_ok_ds (vals := [.agg [.ptr blk baseOff, .int 256 len, .int 256 enc]]) (st1 := st) hbm1 (by
    have hev0 : (((({} : HEnv).insert vPtr (.ptr blk baseOff)).insert vLen (.int 256 len)).insert vEnc (.int 256 enc))[vPtr]? = some (.ptr blk baseOff) := by
      simp only [env_get_ne (Ne.symm hndU.1.2), env_get_ne (Ne.symm hndU.1.1), Std.TreeMap.getElem?_insert_self]
    have hev1 : (((({} : HEnv).insert vPtr (.ptr blk baseOff)).insert vLen (.int 256 len)).insert vEnc (.int 256 enc))[vLen]? = some (.int 256 len) := by
      simp only [env_get_ne (Ne.symm hndU.2.1), Std.TreeMap.getElem?_insert_self]
    simp only [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, hev0, hev1, Std.TreeMap.getElem?_insert_self,
      List.mapM_cons, List.mapM_nil, pure_bind]
    simp [Fe.Sonatina.H.HSection.ctx, Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel,
      Fe.Sonatina.Ty.fieldTys, hlu, Fe.Sonatina.H.Val.fitsEach,
      Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.widths]
    exact ⟨hbaseOff, hlen, henc⟩)
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hbo1 := hbody_nil_eq hbm2; subst hbo1
  dsimp only at hres1
  have hoRet : o = .ret [.agg [.ptr blk baseOff, .int 256 len, .int 256 enc]] st :=
    hblocks_ret_vals_ds hb1T (by simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl) hres1
  -- N side
  have hnf : NoFlags b := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : b.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv2Lt : 2 < b.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hEnt := enterSimpleBody3 (host := specHost regionLen creations) (I := I) (s := s) (w := w)
    (v0 := .ptr addr) (v1 := .int len) (v2 := .int enc) hbn hsb (fun i _ hi => by simp at hi)
  let fr0 := (((frame0 gN b #[] s.cells.size).setVal 0 (.ptr addr)).setVal 1 (.int len)).setVal 2 (.int enc)
  have hfr0_0 : fr0.env[0]? = some (some (.ptr addr)) := by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]
  have hfr0_1 : fr0.env[1]? = some (some (.int len)) := by simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]
  have hfr0_2 : fr0.env[2]? = some (some (.int enc)) := by simp [fr0, Frame.setVal, frame0, hv2Lt]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd0
  have hSt0 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define f0 (.forward o0)⟩, ⟨sid1, .define f1 (.forward o1)⟩,
        ⟨sid2, .define f2 (.forward o2)⟩, ⟨sid3, .define vRes (.aggregateMake resTy flds)⟩][k]? = some st_k) →
      nb0.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  have hS0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hSt0 0 _ rfl, rfl⟩
    (by rw [ho0V]; exact hfr0_0) (by simp [fr0, frame0, hf0Lt])
  let fr1 := (fr0.setVal f0 (.ptr addr)).succ
  have hS1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr1) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr1, fr0, frame0, hbEnt, hnb0], hSt0 1 _ rfl, rfl⟩
    (by rw [ho1V, succ_setVal_env_ne hnd0.2.1.2.1]; exact hfr0_1) (by simp [fr1, fr0, frame0, hf1Lt])
  let fr2 := (fr1.setVal f1 (.int len)).succ
  have hS2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr2) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr2, fr1, fr0, frame0, hbEnt, hnb0], hSt0 2 _ rfl, rfl⟩
    (by rw [ho2V, succ_setVal_env_ne hnd0.2.2.1.2.1, succ_setVal_env_ne hnd0.2.2.1.1]; exact hfr0_2) (by simp [fr2, fr1, fr0, frame0, hf2Lt])
  let fr3 := (fr2.setVal f2 (.int enc)).succ
  have hflds3 : ∃ a b_ c, flds = #[a, b_, c] ∧ a.value = f0 ∧ b_.value = f1 ∧ c.value = f2 := by
    unfold argVals at hfldsV; cases h : flds.toList with | nil => simp [h] at hfldsV | cons a t1 =>
    cases t1 with | nil => simp [h] at hfldsV | cons b_ t2 =>
    cases t2 with | nil => simp [h] at hfldsV | cons c t3 =>
    cases t3 with | cons _ _ => simp [h] at hfldsV | nil =>
    simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfldsV
    exact ⟨a, b_, c, by have := congrArg List.toArray h; simpa using this, hfldsV.1, hfldsV.2.1, hfldsV.2.2⟩
  obtain ⟨a, b_, c, hfldsArr, haV, hbV, hcV⟩ := hflds3
  have hS3 := step_define_aggMake (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3) (vals := #[.ptr addr, .int len, .int enc]) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0], hSt0 3 _ rfl, rfl⟩
    (by
      rw [hfldsArr, Array.mapM_eq_mapM_toList]
      have h0 : fr3.env[f0]? = some (some (.ptr addr)) := by
        rw [succ_setVal_env_ne hnd0.2.2.2.1.2.1, succ_setVal_env_ne hnd0.2.2.2.1.1]
        exact succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hf0Lt])
      have h1 : fr3.env[f1]? = some (some (.int len)) := by
        rw [succ_setVal_env_ne hnd0.2.2.2.2.1.1]
        exact succ_setVal_env_self (fr := fr1) (by simp [fr1, fr0, frame0, hf1Lt])
      have h2 : fr3.env[f2]? = some (some (.int enc)) :=
        succ_setVal_env_self (fr := fr2) (by simp [fr2, fr1, fr0, frame0, hf2Lt])
      simp [Frame.value, haV, hbV, hcV, h0, h1, h2])
    (by simp [fr3, fr2, fr1, fr0, frame0, hvResLt])
  have hStEnd : nb0.statements[4]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  refine ⟨hoRet, fr0, s, w, (fr3.setVal vRes (.agg #[.ptr addr, .int len, .int enc])).succ, hEnt,
    .step hS0 (.step hS1 (.step hS2 (.single hS3))),
    atReturn_some_ds (blk := nb0) (rr := rr) (hnf) (by simp [fr3, fr2, fr1, fr0, frame0, hbEnt, hnb0])
      (hStEnd) htm0 rfl (rfl) (rfl)
      (by rw [hrrV]; exact succ_setVal_env_self (fr := fr3) (by simp [fr3, fr2, fr1, fr0, frame0, hvResLt]))⟩

theorem fromAbiTail_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {len enc : Nat} {rest : List Frame}
    (hok : fromAbiTailOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hlen64 : len < 2 ^ 64)
    (hencEq : enc = 32 + roundUpWords len)
    (hfit32 : 32 ≤ e.len)
    (hwr32 : ∀ j < 32, Written G e.block j)
    (hlenWord : Fe.Sem.bytesNat (w.memory.readWithPadding e.addr 32) = len)
    (hrun : ExecFunc S I gU [.ptr e.block 0, .int 256 len, .int 256 enc] st o) :
    o = .ret [.agg [.ptr e.block 0, .int 256 len, .int 256 enc]] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ptr e.addr, .int len, .int enc] #[] rest s w
      (.agg #[.ptr e.addr, .int len, .int enc]) s w := by
  have hruwLt : roundUpWords len < 2 ^ 64 + 32 := by
    rw [roundUpWords_eq_wordCount_mul_32]; unfold wordCount; omega
  have hencLt : enc < 2 ^ 256 := by omega
  unfold fromAbiTailOk at hok
  split at hok; swap; · cases hok
  rename_i vPtr vLen vEnc b1 f b hus huf hbn
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hsb, _, hndU0, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vRw ruwU aLen vExp vOvf aRw aOvf bidPan bidCmpSz hb1B hb1T
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hrest
  obtain ⟨haLen, haRw, haOvf, hndU1, hrest2⟩ := hrest
  subst aLen aRw aOvf
  split at hrest2; swap; · cases hrest2
  rename_i bPan bCmpSz hbPan hbCmpSz
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, and_assoc] at hrest2
  obtain ⟨_, hbCmpP, hrest3⟩ := hrest2
  split at hrest3; swap; · cases hrest3
  rename_i vEqSz aEnc aExp vNeSz aEqSz aNeSz bidInv bidChkW hbCmpB hbCmpT
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hrest3
  obtain ⟨haEnc, haExp, haEqSz, haNeSz, hndU2, hrest4⟩ := hrest3
  subst aEnc aExp aEqSz aNeSz
  split at hrest4; swap; · cases hrest4
  rename_i bInv bChkW hbInv hbChkW
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, and_assoc] at hrest4
  obtain ⟨_, hbChkP, hrest5⟩ := hrest4
  split at hrest5; swap; · cases hrest5
  rename_i vW0 mwaU aPtr vEqL aW0 aLen2 vNeL aEqL aNeL bidInv2 bidOk hbChkB hbChkT
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hrest5
  obtain ⟨haPtr, haW0, haLen2, haEqL, haNeL, hndU3, _, hrest6⟩ := hrest5
  subst aPtr aW0 aLen2 aEqL aNeL
  split at hrest6; swap; · cases hrest6
  rename_i bOk hbOk
  simp only [Bool.and_eq_true, List.isEmpty_iff, and_assoc] at hrest6
  obtain ⟨hbOkP, hbOkB, hrest7⟩ := hrest6
  split at hrest7; swap; · cases hrest7
  rename_i bidRet hbOkT
  split at hrest7; swap; · cases hrest7
  rename_i bRet hbRet
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest7
  obtain ⟨hbRetP, hrest8⟩ := hrest7
  split at hrest8; swap; · cases hrest8
  rename_i vRes resTy fvatU aP aL aE rRes hbRetB hbRetT
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hrest8
  obtain ⟨_, haP, haL, haE, hrRes, hnbOk⟩ := hrest8
  subst aP aL aE rRes
  split at hnbOk; swap; · cases hnbOk
  rename_i nb0 nb2 nb3 nb4 hnb0 hnb2 hnb3 hnb4
  simp only [Bool.and_eq_true, Array.isEmpty_iff, and_assoc] at hnbOk
  obtain ⟨hp0, hp2, hp3, hp4, hnb0Ok⟩ := hnbOk
  split at hnb0Ok; swap; · cases hnb0Ok
  rename_i sid0 v32 c32 sid1 vlf fl sid2 vl256 sc toTy sid3 vrw csRuw ruwN aRuw eRuw
    sid4 vadd l1 r1 sid5 vexp fa sid6 venc fe sid7 vne l2 r2 cnd0 t1 t4 hss0 htm0
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb0Ok
  obtain ⟨hv32Lt, hvlfLt, hvl256Lt, hvrwLt, hvaddLt, hvexpLt, hvencLt, hvneLt, hnd0,
    htu32, htuLf, htoTy, _, _, htuEnc,
    hc32, hflV, hscV, haRuw, hl1V, hr1V, hfaV, hfeV, hl2V, hr2V, hcnd0V, ht1B, ht1A, ht4B, ht4A,
    hnb2Ok, hnb3Ok, hnb4Ok⟩ := hnb0Ok
  split at hnb2Ok; swap; · cases hnb2Ok
  rename_i sid2_0 vu cu sid2_1 vuf fu t3 hss2 htm2
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb2Ok
  obtain ⟨hvuLt, hvufLt, hnd2, hcu, hfuV, ht3B, ht3A⟩ := hnb2Ok
  split at hnb3Ok; swap; · cases hnb3Ok
  rename_i sid3_0 vresN csFv fvatN aFv eFv rr3 hss3 htm3
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hnb3Ok
  obtain ⟨hvresNLt, haFv, hrr3V, hfvatOk⟩ := hnb3Ok
  split at hnb4Ok; swap; · cases hnb4Ok
  rename_i sid4_0 vz cz sid4_1 vw0 csMw mwaN aMw eMw sid4_2 vlf2 fl2 sid4_3 vl256b sc2 toTy2
    sid4_4 vne2 l3 r3 cnd4 t1b t2b hss4 htm4
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb4Ok
  obtain ⟨hvzLt, hvw0Lt, hvlf2Lt, hvl256bLt, hvne2Lt, hnd4, htuW0, htuLf2, htoTy2, _,
    hcz, haMw, hfl2V, hsc2V, hl3V, hr3V, hcnd4V, _, _, ht2bB, ht2bA, hruwOk, hmwaOk⟩ := hnb4Ok
  -- U execution: b1 -> bCmpSz -> bChkW -> bOk -> bRet
  obtain ⟨fU, env0, hfU, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  rw [huf] at hfU; cases hfU
  have henv0 := bindVals_three_eq hbind; subst henv0
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndU0 hndU1 hndU2 hndU3
  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
  rw [hb1B] at hbm1
  obtain ⟨oRuw, hcRuw, hbm2⟩ := hbody_call_out_ds (vs := [.int 256 len]) hbm1 (by
    simp only [List.mapM_cons, List.mapM_nil, evalOp, env_get_ne (Ne.symm hndU0.2.1), Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
  have ⟨hoRuw, _⟩ := roundUpWords_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s) (w := w) (rest := []) hruwOk hlen64 hcRuw
  subst hoRuw
  obtain ⟨env1, hbv1, hbm3⟩ := hbm2
  have henv1 := bindVals_one_eq hbv1; subst henv1
  have hsumInt : (((((32 : Nat) : Int) + ((roundUpWords len : Nat) : Int)) % (2 ^ 256 : Int)).toNat) = enc := by omega
  obtain ⟨env2, hbv2, hbm4⟩ := hbody_step_ok_ds (vals := [.int 256 enc, .int 1 0]) (st1 := st) hbm3 (by
    simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
      Fe.Sonatina.OvfOp.eval, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
      Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hsumInt, ← hencEq,
      show ¬(2 ^ 256 ≤ enc) by omega, ↓reduceIte, beq_self_eq_true]; rfl)
  have henv2 := bindVals_two_eq hbv2; subst henv2
  have hbo1 := hbody_nil_eq hbm4; subst hbo1
  dsimp only at hres1
  have hblksCmp := hblocks_br_next_ds (cond := false) hb1T (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hres1
  simp only [Bool.false_eq_true, ↓reduceIte] at hblksCmp
  obtain ⟨boCmp, hbmCmp, hresCmp⟩ := hblocks_step_body hbCmpSz hbCmpP hblksCmp
  rw [hbCmpB] at hbmCmp
  let envCmp : HEnv := (((((({} : HEnv).insert vPtr (.ptr e.block 0)).insert vLen (.int 256 len)).insert
    vEnc (.int 256 enc)).insert vRw (.int 256 (roundUpWords len))).insert vExp (.int 256 enc)).insert vOvf (.int 1 0)
  have hEvEnc2 : evalOp envCmp (.var vEnc) = some (.int 256 enc) := by
    simp only [envCmp, evalOp, env_get_ne (Ne.symm hndU1.2.2.1.2.2), env_get_ne (Ne.symm hndU1.2.2.1.2.1),
      env_get_ne (Ne.symm hndU1.2.2.1.1), Std.TreeMap.getElem?_insert_self]
  have hEvExp2 : evalOp envCmp (.var vExp) = some (.int 256 enc) := by
    simp only [envCmp, evalOp, env_get_ne (Ne.symm hndU1.2.2.2.2.1), Std.TreeMap.getElem?_insert_self]
  obtain ⟨envC1, hbvC1, hbmC2⟩ := hbody_step_ok_ds (vals := [.int 1 1]) (st1 := st) hbmCmp (by
    show stepInst S.ctx I envCmp st _ = _
    simp only [stepInst, evalOp, show envCmp[vEnc]? = some (.int 256 enc) from hEvEnc2,
      show envCmp[vExp]? = some (.int 256 enc) from hEvExp2,
      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, beq_self_eq_true, ↓reduceIte])
  have henvC1 := bindVals_one_eq hbvC1; subst henvC1
  obtain ⟨envC2, hbvC2, hbmC3⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st) hbmC2 (by
    simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, ↓reduceIte]; rfl)
  have henvC2 := bindVals_one_eq hbvC2; subst henvC2
  have hboCmp := hbody_nil_eq hbmC3; subst hboCmp
  dsimp only at hresCmp
  have hblksChk := hblocks_br_next_ds (cond := false) hbCmpT (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hresCmp
  simp only [Bool.false_eq_true, ↓reduceIte] at hblksChk
  obtain ⟨boChk, hbmChk, hresChk⟩ := hblocks_step_body hbChkW hbChkP hblksChk
  rw [hbChkB] at hbmChk
  let envChk : HEnv := (envCmp.insert vEqSz (.int 1 1)).insert vNeSz (.int 1 0)
  have hEvPtrC : evalOp envChk (.var vPtr) = some (.ptr e.block 0) := by
    simp only [envChk, envCmp, evalOp, env_get_ne (Ne.symm hndU2.1.2.2.2), env_get_ne (Ne.symm hndU2.1.2.2.1),
      env_get_ne (Ne.symm hndU1.1.2.2.2.2), env_get_ne (Ne.symm hndU1.1.2.2.2.1), env_get_ne (Ne.symm hndU1.1.2.2.1),
      env_get_ne (Ne.symm hndU0.1.2), env_get_ne (Ne.symm hndU0.1.1), Std.TreeMap.getElem?_insert_self]
  have hEvLenC : evalOp envChk (.var vLen) = some (.int 256 len) := by
    simp only [envChk, envCmp, evalOp, env_get_ne (Ne.symm hndU2.2.1.2.2), env_get_ne (Ne.symm hndU2.2.1.2.1),
      env_get_ne (Ne.symm hndU1.2.1.2.2.2), env_get_ne (Ne.symm hndU1.2.1.2.2.1), env_get_ne (Ne.symm hndU1.2.1.2.1),
      env_get_ne (Ne.symm hndU0.2.1), Std.TreeMap.getElem?_insert_self]
  have hEvEncC : evalOp envChk (.var vEnc) = some (.int 256 enc) := by
    simp only [envChk, evalOp, env_get_ne (Ne.symm hndU2.2.2.1.2), env_get_ne (Ne.symm hndU2.2.2.1.1)]
    exact hEvEnc2
  obtain ⟨oMw, hcMw, hbmChk2⟩ := hbody_call_out_ds (vs := [.ptr e.block 0, .int 256 0]) hbmChk (by
    show ([Fe.Sonatina.Operand.var vPtr, Fe.Sonatina.Operand.imm 256 0].mapM (evalOp envChk)) = _
    simp only [List.mapM_cons, List.mapM_nil, evalOp, show envChk[vPtr]? = some (.ptr e.block 0) from hEvPtrC, pure_bind]; rfl)
  have ⟨hoMw, _⟩ := memWordAt_sound (regionLen := regionLen) (creations := creations) (I := I)
    (baseOff := 0) (off := 0) (rest := []) hmwaOk hrel he (by omega) (by simpa using hwr32) (by decide) hcMw
  simp only [Nat.add_zero, hlenWord] at hoMw
  subst hoMw
  obtain ⟨envW1, hbvW1, hbmChk3⟩ := hbmChk2
  have henvW1 := bindVals_one_eq hbvW1; subst henvW1
  obtain ⟨envW2, hbvW2, hbmChk4⟩ := hbody_step_ok_ds (vals := [.int 1 1]) (st1 := st) hbmChk3 (by
    show stepInst S.ctx I (envChk.insert vW0 (.int 256 len)) st _ = _
    simp only [stepInst, evalOp, env_get_ne (Ne.symm hndU3.2.1.2.1),
      show envChk[vLen]? = some (.int 256 len) from hEvLenC, Std.TreeMap.getElem?_insert_self,
      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
      Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, beq_self_eq_true, ↓reduceIte])
  have henvW2 := bindVals_one_eq hbvW2; subst henvW2
  obtain ⟨envW3, hbvW3, hbmChk5⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st) hbmChk4 (by
    simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, ↓reduceIte]; rfl)
  have henvW3 := bindVals_one_eq hbvW3; subst henvW3
  have hboChk := hbody_nil_eq hbmChk5; subst hboChk
  dsimp only at hresChk
  have hblksOk := hblocks_br_next_ds (cond := false) hbChkT (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hresChk
  simp only [Bool.false_eq_true, ↓reduceIte] at hblksOk
  obtain ⟨boOk, hbmOk, hresOk⟩ := hblocks_step_body hbOk hbOkP hblksOk
  rw [hbOkB] at hbmOk; have hboOk := hbody_nil_eq hbmOk; subst hboOk
  dsimp only at hresOk
  have hblksRet := hblocks_jump_next_ds hbOkT hresOk
  obtain ⟨boRet, hbmRet, hresRet⟩ := hblocks_step_body hbRet hbRetP hblksRet
  rw [hbRetB] at hbmRet
  obtain ⟨oFv, hcFv, hbmRet2⟩ := hbody_call_out_ds (vs := [.ptr e.block 0, .int 256 len, .int 256 enc]) hbmRet (by
    show ([Fe.Sonatina.Operand.var vPtr, Fe.Sonatina.Operand.var vLen, Fe.Sonatina.Operand.var vEnc].mapM
      (evalOp (((envChk.insert vW0 (.int 256 len)).insert vEqL (.int 1 1)).insert vNeL (.int 1 0)))) = _
    simp only [List.mapM_cons, List.mapM_nil, evalOp,
      env_get_ne (Ne.symm hndU3.1.2.2.2.2), env_get_ne (Ne.symm hndU3.1.2.2.2.1), env_get_ne (Ne.symm hndU3.1.2.2.1),
      show envChk[vPtr]? = some (.ptr e.block 0) from hEvPtrC,
      env_get_ne (Ne.symm hndU3.2.1.2.2.2), env_get_ne (Ne.symm hndU3.2.1.2.2.1), env_get_ne (Ne.symm hndU3.2.1.2.1),
      show envChk[vLen]? = some (.int 256 len) from hEvLenC,
      env_get_ne (Ne.symm hndU3.2.2.1.2.2), env_get_ne (Ne.symm hndU3.2.2.1.2.1), env_get_ne (Ne.symm hndU3.2.2.1.1),
      show envChk[vEnc]? = some (.int 256 enc) from hEvEncC, pure_bind]; rfl)
  have ⟨hoFv, _⟩ := fromValidatedAbiTail_sound (regionLen := regionLen) (creations := creations) (I := I)
    (addr := e.addr) (s := s) (w := w) (rest := []) hfvatOk (by decide : 0 < 2 ^ 256) (by omega) hencLt hcFv
  subst hoFv
  obtain ⟨envR, hbvR, hbmRet3⟩ := hbmRet2
  have henvR := bindVals_one_eq hbvR; subst henvR
  have hboRet := hbody_nil_eq hbmRet3; subst hboRet
  dsimp only at hresRet
  have hoRet : o = .ret [.agg [.ptr e.block 0, .int 256 len, .int 256 enc]] st :=
    hblocks_ret_vals_ds hbRetT (by simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl) hresRet
  -- N execution: nb0 -> nb4 -> nb2 -> nb3 -> fromValidatedAbiTail
  have hnf : NoFlags b := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hbEnt : b.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv2Lt : 2 < b.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hEnt := enterSimpleBody3 (host := specHost regionLen creations) (I := I) (s := s) (w := w)
    (v0 := .ptr e.addr) (v1 := .int len) (v2 := .int enc) hbn hsb (fun i _ hi => by simp at hi)
  let fr0 := (((frame0 gN b #[] s.cells.size).setVal 0 (.ptr e.addr)).setVal 1 (.int len)).setVal 2 (.int enc)
  have hfr0_0 : fr0.env[0]? = some (some (.ptr e.addr)) := by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]
  have hfr0_1 : fr0.env[1]? = some (some (.int len)) := by simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]
  have hfr0_2 : fr0.env[2]? = some (some (.int enc)) := by simp [fr0, Frame.setVal, frame0, hv2Lt]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd0 hnd2 hnd4
  have hSt0 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define v32 (.const c32)⟩, ⟨sid1, .define vlf (.forward fl)⟩,
        ⟨sid2, .define vl256 (.scalarCast sc toTy)⟩, ⟨sid3, .define vrw (.call csRuw ruwN aRuw eRuw)⟩,
        ⟨sid4, .define vadd (.binary (.add .checked) l1 r1)⟩, ⟨sid5, .define vexp (.forward fa)⟩,
        ⟨sid6, .define venc (.forward fe)⟩, ⟨sid7, .define vne (.binary (.comp .notEq) l2 r2)⟩][k]? = some st_k) →
      nb0.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  have hN0_0 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0, frame0, hbEnt, hnb0], hSt0 0 _ rfl, rfl⟩
    (by decide : 32 < 2 ^ 256) (sconstInt?_to_is hc32) (by simp [fr0, frame0, hv32Lt])
  let fr0_1 := (fr0.setVal v32 (.int 32)).succ
  have hN0_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_1) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 1 _ rfl, rfl⟩
    (by rw [hflV, succ_setVal_env_ne hnd0.2.1.2.1]; exact hfr0_1) (by simp [fr0_1, fr0, frame0, hvlfLt])
  let fr0_2 := (fr0_1.setVal vlf (.int len)).succ
  have hAnyLf : isAnyIntVal P b vlf = true := by
    obtain ⟨vi, ti, hvi, hti, htk⟩ := isU256Val_spec htuLf
    unfold isAnyIntVal; simp [hvi, hti, htk]
  have hN0_2 := step_define_scalarCast_u256 (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_2) (rest := rest) (s := s) (w := w)
    ⟨hnf, by simp [fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 2 _ rfl, rfl⟩
    (by show isAnyIntVal P b sc.value = true; rw [hscV]; exact hAnyLf) htoTy
    (by rw [hscV]; exact succ_setVal_env_self (fr := fr0_1) (by simp [fr0_1, fr0, frame0, hvlfLt]))
    (by omega) (by simp [fr0_2, fr0_1, fr0, frame0, hvl256Lt])
  let fr0_3 := (fr0_2.setVal vl256 (.int len)).succ
  obtain ⟨heRuw, hmaRuw⟩ := mapM_args_1_ds (fr := fr0_3) haRuw (succ_setVal_env_self (fr := fr0_2) (by simp [fr0_2, fr0_1, fr0, frame0, hvl256Lt]))
  subst heRuw
  have hruwB : (bodyOf P ruwN).isSome = true := by
    cases h : bodyOf P ruwN with | none => unfold roundUpWordsOk at hruwOk; simp [h] at hruwOk | some _ => rfl
  have hRuwRet := (roundUpWords_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s) (w := w) (rest := { fr0_3 with work := [], pending := some ⟨.define vrw, #[]⟩ } :: rest)
    hruwOk hlen64 hcRuw).2
  have hN0_3 : Steps P (specHost regionLen creations) I ⟨fr0_3 :: rest⟩ s w
      ⟨(fr0_3.setVal vrw (.int (roundUpWords len))).succ :: rest⟩ s w :=
    steps_call_body_define ⟨hnf, by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, hbEnt, hnb0], hSt0 3 _ rfl, rfl⟩
      hmaRuw hruwB (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, hvrwLt]) rfl hRuwRet
  let fr0_4_raw := (fr0_3.setVal vrw (.int (roundUpWords len))).succ
  obtain ⟨fr0_4, hfr0_4Eq, h04F, h04B, h04Blk, h04St, h04W, h04Pend, _, h04Sz, h04Env, h04Sess, h04Bor, _⟩ :=
    frame_seal_ds (fr := fr0_4_raw) (f := gN) (b := b) (blk := 0) (st := 4) (rs := fr0_4_raw.roots) (n := b.values.size)
      rfl rfl hbEnt rfl rfl rfl rfl (by simp [fr0_4_raw, fr0_3, fr0_2, fr0_1, fr0, frame0])
  have h04_0 : fr0_4.env[0]? = some (some (.ptr e.addr)) := by
    rw [h04Env, succ_setVal_env_ne hnd0.1.2.2.2.2.2.1, succ_setVal_env_ne hnd0.1.2.2.2.2.1,
      succ_setVal_env_ne hnd0.1.2.2.2.1, succ_setVal_env_ne hnd0.1.2.2.1]; exact hfr0_0
  have h04_1 : fr0_4.env[1]? = some (some (.int len)) := by
    rw [h04Env, succ_setVal_env_ne hnd0.2.1.2.2.2.2.1, succ_setVal_env_ne hnd0.2.1.2.2.2.1,
      succ_setVal_env_ne hnd0.2.1.2.2.1, succ_setVal_env_ne hnd0.2.1.2.1]; exact hfr0_1
  have h04_2 : fr0_4.env[2]? = some (some (.int enc)) := by
    rw [h04Env, succ_setVal_env_ne hnd0.2.2.1.2.2.2.1, succ_setVal_env_ne hnd0.2.2.1.2.2.1,
      succ_setVal_env_ne hnd0.2.2.1.2.1, succ_setVal_env_ne hnd0.2.2.1.1]; exact hfr0_2
  have h04_32 : fr0_4.env[v32]? = some (some (.int 32)) := by
    rw [h04Env, succ_setVal_env_ne hnd0.2.2.2.1.2.2.1, succ_setVal_env_ne hnd0.2.2.2.1.2.1,
      succ_setVal_env_ne hnd0.2.2.2.1.1]
    exact succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hv32Lt])
  have h04_rw : fr0_4.env[vrw]? = some (some (.int (roundUpWords len))) := by
    rw [h04Env]; exact succ_setVal_env_self (fr := fr0_3) (by simp [fr0_3, fr0_2, fr0_1, fr0, frame0, hvrwLt])
  have hN0_4 := (step_define_checkedAdd256 (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_4) (rest := rest) (s := s) (w := w)
    ⟨h04B ▸ hnf, by rw [h04B, h04Blk]; exact hnb0, by rw [h04St]; exact hSt0 4 _ rfl, h04W⟩
    (by rw [h04B, hl1V]; exact htu32)
    (by rw [hl1V]; exact h04_32) (by rw [hr1V]; exact h04_rw)
    (by decide : 32 < 2 ^ 256) (by omega) (by rw [h04Sz]; exact hvaddLt)).1 (by omega)
  rw [← hencEq] at hN0_4
  let fr0_5 := (fr0_4.setVal vadd (.int enc)).succ
  have hN0_5 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_5) (rest := rest) (s := s) (w := w)
    ⟨h04B ▸ hnf, by show fr0_4.body.blocks[fr0_4.block]? = _; rw [h04B, h04Blk]; exact hnb0,
     by show nb0.statements[fr0_4.stmt + 1]? = _; rw [h04St]; exact hSt0 5 _ rfl, rfl⟩
    (by rw [hfaV]; exact succ_setVal_env_self (fr := fr0_4) (by rw [h04Sz]; exact hvaddLt))
    (by rw [succ_setVal_env_size, h04Sz]; exact hvexpLt)
  let fr0_6 := (fr0_5.setVal vexp (.int enc)).succ
  have hN0_6 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_6) (rest := rest) (s := s) (w := w)
    ⟨h04B ▸ hnf, by show fr0_4.body.blocks[fr0_4.block]? = _; rw [h04B, h04Blk]; exact hnb0,
     by show nb0.statements[fr0_4.stmt + 1 + 1]? = _; rw [h04St]; exact hSt0 6 _ rfl, rfl⟩
    (by rw [hfeV, succ_setVal_env_ne hnd0.2.2.1.2.2.2.2.2.1, succ_setVal_env_ne hnd0.2.2.1.2.2.2.2.1]; exact h04_2)
    (by rw [succ_setVal_env_size, succ_setVal_env_size, h04Sz]; exact hvencLt)
  let fr0_7 := (fr0_6.setVal venc (.int enc)).succ
  have hN0_7 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_7) (rest := rest) (s := s) (w := w)
    ⟨h04B ▸ hnf, by show fr0_4.body.blocks[fr0_4.block]? = _; rw [h04B, h04Blk]; exact hnb0,
     by show nb0.statements[fr0_4.stmt + 1 + 1 + 1]? = _; rw [h04St]; exact hSt0 7 _ rfl, rfl⟩
    (by rw [hl2V]; exact succ_setVal_env_self (fr := fr0_6) (by rw [succ_setVal_env_size, succ_setVal_env_size, h04Sz]; exact hvencLt))
    (by rw [hr2V, succ_setVal_env_ne hnd0.2.2.2.2.2.2.2.2.1.1]; exact succ_setVal_env_self (fr := fr0_5) (by rw [succ_setVal_env_size, h04Sz]; exact hvexpLt))
    (by show isU256Val P fr0_4.body l2.value = true; rw [h04B, hl2V]; exact htuEnc)
    (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h04Sz]; exact hvneLt)
  have hneF : Fe.Sem.IntTy.compare .notEq (enc : Int) (enc : Int) = false := by simp [Fe.Sem.IntTy.compare]
  rw [hneF] at hN0_7
  let fr0_8 := (fr0_7.setVal vne (.bool false)).succ
  have hSt0End : nb0.statements[8]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  have hBr4 : StepTo P (specHost regionLen creations) I ⟨fr0_8 :: rest⟩ s w
      ⟨{ fr0_8 with block := 4, stmt := 0, work := [] } :: rest⟩ s w := by
    have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr0_8) (blk := nb0) (tgtBlk := nb4) (cnd := cnd0) (tT := t1) (tF := t4) (cond := false)
      (rest := rest) (s := s) (w := w)
      (h04B ▸ hnf) (by show fr0_4.body.blocks[fr0_4.block]? = _; rw [h04B, h04Blk]; exact hnb0)
      (by show nb0.statements[fr0_4.stmt + 1 + 1 + 1 + 1]? = none; rw [h04St]; exact hSt0End) rfl htm0
      (by rw [hcnd0V]; exact succ_setVal_env_self (fr := fr0_7) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h04Sz]; exact hvneLt))
      (by show fr0_4.body.blocks[t4.block]? = some nb4; rw [h04B, ht4B]; exact hnb4) hp4 (by simp [ht4A])
    simpa [ht4B] using h
  let fr4_0_raw : Frame := { fr0_8 with block := 4, stmt := 0, work := [] }
  obtain ⟨fr4_0, hfr4_0Eq, h40F, h40B, h40Blk, h40St, h40W, h40Pend, _, h40Sz, h40Env, h40Sess, h40Bor, _⟩ :=
    frame_seal_ds (fr := fr4_0_raw) (f := gN) (b := b) (blk := 4) (st := 0) (rs := fr4_0_raw.roots) (n := b.values.size)
      h04F h04B rfl rfl rfl h04Pend rfl (by simp [fr4_0_raw, fr0_8, fr0_7, fr0_6, fr0_5, h04Sz])
  have h40_0 : fr4_0.env[0]? = some (some (.ptr e.addr)) := by
    rw [h40Env, succ_setVal_env_ne hnd0.1.2.2.2.2.2.2.2.2.2, succ_setVal_env_ne hnd0.1.2.2.2.2.2.2.2.2.1,
      succ_setVal_env_ne hnd0.1.2.2.2.2.2.2.2.1, succ_setVal_env_ne hnd0.1.2.2.2.2.2.2.1]; exact h04_0
  have h40_1 : fr4_0.env[1]? = some (some (.int len)) := by
    rw [h40Env, succ_setVal_env_ne hnd0.2.1.2.2.2.2.2.2.2.2, succ_setVal_env_ne hnd0.2.1.2.2.2.2.2.2.2.1,
      succ_setVal_env_ne hnd0.2.1.2.2.2.2.2.2.1, succ_setVal_env_ne hnd0.2.1.2.2.2.2.2.1]; exact h04_1
  have h40_2 : fr4_0.env[2]? = some (some (.int enc)) := by
    rw [h40Env, succ_setVal_env_ne hnd0.2.2.1.2.2.2.2.2.2.2, succ_setVal_env_ne hnd0.2.2.1.2.2.2.2.2.2.1,
      succ_setVal_env_ne hnd0.2.2.1.2.2.2.2.2.1, succ_setVal_env_ne hnd0.2.2.1.2.2.2.2.1]; exact h04_2
  -- Step nb4: 5 statements -> branch false -> nb2 -> nb3
  have hSt4 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid4_0, .define vz (.const cz)⟩, ⟨sid4_1, .define vw0 (.call csMw mwaN aMw eMw)⟩,
        ⟨sid4_2, .define vlf2 (.forward fl2)⟩, ⟨sid4_3, .define vl256b (.scalarCast sc2 toTy2)⟩,
        ⟨sid4_4, .define vne2 (.binary (.comp .notEq) l3 r3)⟩][k]? = some st_k) → nb4.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss4]; exact hk
  have hN4_0 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr4_0) (rest := rest) (s := s) (w := w)
    ⟨h40B ▸ hnf, by rw [h40B, h40Blk]; exact hnb4, by rw [h40St]; exact hSt4 0 _ rfl, h40W⟩
    (by decide : 0 < 2 ^ 256) (sconstInt?_to_is hcz) (by rw [h40Sz]; exact hvzLt)
  let fr4_1 := (fr4_0.setVal vz (.int 0)).succ
  obtain ⟨heMw, hmaMw⟩ := mapM_args_2_ds (fr := fr4_1) haMw
    (by rw [succ_setVal_env_ne hnd4.1.2.2.1]; exact h40_0)
    (succ_setVal_env_self (fr := fr4_0) (by rw [h40Sz]; exact hvzLt))
  subst heMw
  have hmwaB : (bodyOf P mwaN).isSome = true := by
    cases h : bodyOf P mwaN with | none => unfold memWordAtOk at hmwaOk; simp [h] at hmwaOk | some _ => rfl
  have hMwRet := (memWordAt_sound (regionLen := regionLen) (creations := creations) (I := I)
    (baseOff := 0) (off := 0) (rest := { fr4_1 with work := [], pending := some ⟨.define vw0, #[]⟩ } :: rest)
    hmwaOk hrel he (by omega) (by simpa using hwr32) (by decide) hcMw).2
  simp only [Nat.add_zero, hlenWord] at hMwRet
  have hN4_1 : Steps P (specHost regionLen creations) I ⟨fr4_1 :: rest⟩ s w
      ⟨(fr4_1.setVal vw0 (.int len)).succ :: rest⟩ s w :=
    steps_call_body_define
      ⟨h40B ▸ hnf, by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4,
       by show nb4.statements[fr4_0.stmt + 1]? = _; rw [h40St]; exact hSt4 1 _ rfl, rfl⟩
      hmaMw hmwaB (by rw [succ_setVal_env_size, h40Sz]; exact hvw0Lt) h40Pend hMwRet
  let fr4_2 := (fr4_1.setVal vw0 (.int len)).succ
  have hN4_2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr4_2) (rest := rest) (s := s) (w := w)
    ⟨h40B ▸ hnf, by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4,
     by show nb4.statements[fr4_0.stmt + 1 + 1]? = _; rw [h40St]; exact hSt4 2 _ rfl, rfl⟩
    (by rw [hfl2V, succ_setVal_env_ne hnd4.2.1.2.2.1, succ_setVal_env_ne hnd4.2.1.2.1]; exact h40_1)
    (by rw [succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvlf2Lt)
  let fr4_3 := (fr4_2.setVal vlf2 (.int len)).succ
  have hAnyLf2 : isAnyIntVal P b vlf2 = true := by
    obtain ⟨vi, ti, hvi, hti, htk⟩ := isU256Val_spec htuLf2
    unfold isAnyIntVal; simp [hvi, hti, htk]
  have hN4_3 := step_define_scalarCast_u256 (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr4_3) (rest := rest) (s := s) (w := w)
    ⟨h40B ▸ hnf, by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4,
     by show nb4.statements[fr4_0.stmt + 1 + 1 + 1]? = _; rw [h40St]; exact hSt4 3 _ rfl, rfl⟩
    (by show isAnyIntVal P fr4_0.body sc2.value = true; rw [h40B, hsc2V]; exact hAnyLf2) htoTy2
    (by rw [hsc2V]; exact succ_setVal_env_self (fr := fr4_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvlf2Lt))
    (by omega) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvl256bLt)
  let fr4_4 := (fr4_3.setVal vl256b (.int len)).succ
  have hN4_4 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr4_4) (rest := rest) (s := s) (w := w)
    ⟨h40B ▸ hnf, by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4,
     by show nb4.statements[fr4_0.stmt + 1 + 1 + 1 + 1]? = _; rw [h40St]; exact hSt4 4 _ rfl, rfl⟩
    (by rw [hl3V, succ_setVal_env_ne hnd4.2.2.2.2.1.2.1, succ_setVal_env_ne hnd4.2.2.2.2.1.1]; exact succ_setVal_env_self (fr := fr4_1) (by rw [succ_setVal_env_size, h40Sz]; exact hvw0Lt))
    (by rw [hr3V]; exact succ_setVal_env_self (fr := fr4_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvl256bLt))
    (by show isU256Val P fr4_0.body l3.value = true; rw [h40B, hl3V]; exact htuW0)
    (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvne2Lt)
  have hneF2 : Fe.Sem.IntTy.compare .notEq (len : Int) (len : Int) = false := by simp [Fe.Sem.IntTy.compare]
  rw [hneF2] at hN4_4
  let fr4_5 := (fr4_4.setVal vne2 (.bool false)).succ
  have hSt4End : nb4.statements[5]? = none := by rw [← Array.getElem?_toList, hss4]; rfl
  have hBr2 : StepTo P (specHost regionLen creations) I ⟨fr4_5 :: rest⟩ s w
      ⟨{ fr4_5 with block := 2, stmt := 0, work := [] } :: rest⟩ s w := by
    have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr4_5) (blk := nb4) (tgtBlk := nb2) (cnd := cnd4) (tT := t1b) (tF := t2b) (cond := false)
      (rest := rest) (s := s) (w := w)
      (h40B ▸ hnf) (by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4)
      (by show nb4.statements[fr4_0.stmt + 1 + 1 + 1 + 1 + 1]? = none; rw [h40St]; exact hSt4End) rfl htm4
      (by rw [hcnd4V]; exact succ_setVal_env_self (fr := fr4_4) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvne2Lt))
      (by show fr4_0.body.blocks[t2b.block]? = some nb2; rw [h40B, ht2bB]; exact hnb2) hp2 (by simp [ht2bA])
    simpa [ht2bB] using h
  let fr2_0_raw : Frame := { fr4_5 with block := 2, stmt := 0, work := [] }
  obtain ⟨fr2_0, hfr2_0Eq, h20F, h20B, h20Blk, h20St, h20W, h20Pend, _, h20Sz, h20Env, h20Sess, h20Bor, _⟩ :=
    frame_seal_ds (fr := fr2_0_raw) (f := gN) (b := b) (blk := 2) (st := 0) (rs := fr2_0_raw.roots) (n := b.values.size)
      h40F h40B rfl rfl rfl h40Pend rfl (by simp [fr2_0_raw, fr4_5, fr4_4, fr4_3, fr4_2, fr4_1, h40Sz])
  have h20_0 : fr2_0.env[0]? = some (some (.ptr e.addr)) := by
    rw [h20Env, succ_setVal_env_ne hnd4.1.2.2.2.2.2.2, succ_setVal_env_ne hnd4.1.2.2.2.2.2.1,
      succ_setVal_env_ne hnd4.1.2.2.2.2.1, succ_setVal_env_ne hnd4.1.2.2.2.1, succ_setVal_env_ne hnd4.1.2.2.1]; exact h40_0
  have h20_1 : fr2_0.env[1]? = some (some (.int len)) := by
    rw [h20Env, succ_setVal_env_ne hnd4.2.1.2.2.2.2.2, succ_setVal_env_ne hnd4.2.1.2.2.2.2.1,
      succ_setVal_env_ne hnd4.2.1.2.2.2.1, succ_setVal_env_ne hnd4.2.1.2.2.1, succ_setVal_env_ne hnd4.2.1.2.1]; exact h40_1
  have h20_2 : fr2_0.env[2]? = some (some (.int enc)) := by
    rw [h20Env, succ_setVal_env_ne hnd4.2.2.1.2.2.2.2, succ_setVal_env_ne hnd4.2.2.1.2.2.2.1,
      succ_setVal_env_ne hnd4.2.2.1.2.2.1, succ_setVal_env_ne hnd4.2.2.1.2.1, succ_setVal_env_ne hnd4.2.2.1.1]; exact h40_2
  -- nb2 -> nb3 -> fromValidatedAbiTail
  have hN2_0 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr2_0) (rest := rest) (s := s) (w := w)
    ⟨h20B ▸ hnf, by rw [h20B, h20Blk]; exact hnb2, by rw [h20St, ← Array.getElem?_toList, hss2]; rfl, h20W⟩
    hcu (by rw [h20Sz]; exact hvuLt)
  let fr2_1 := (fr2_0.setVal vu unitValue).succ
  have hN2_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr2_1) (rest := rest) (s := s) (w := w)
    ⟨h20B ▸ hnf, by show fr2_0.body.blocks[fr2_0.block]? = _; rw [h20B, h20Blk]; exact hnb2,
     by show nb2.statements[fr2_0.stmt + 1]? = _; rw [h20St, ← Array.getElem?_toList, hss2]; rfl, rfl⟩
    (by rw [hfuV]; exact succ_setVal_env_self (fr := fr2_0) (by rw [h20Sz]; exact hvuLt))
    (by rw [succ_setVal_env_size, h20Sz]; exact hvufLt)
  let fr2_2 := (fr2_1.setVal vuf unitValue).succ
  have hG3 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr2_2) (blk := nb2) (tgtBlk := nb3) (tgt := t3)
    (rest := rest) (s := s) (w := w)
    (h20B ▸ hnf) (by show fr2_0.body.blocks[fr2_0.block]? = _; rw [h20B, h20Blk]; exact hnb2)
    (by show nb2.statements[fr2_0.stmt + 1 + 1]? = none; rw [h20St, ← Array.getElem?_toList, hss2]; rfl) rfl htm2
    (by show fr2_0.body.blocks[t3.block]? = some nb3; rw [h20B, ht3B]; exact hnb3) hp3 ht3A
  let fr3_0 : Frame := { fr2_2 with block := t3.block, stmt := 0, work := [] }
  have h30_0 : fr3_0.env[0]? = some (some (.ptr e.addr)) := by
    rw [succ_setVal_env_ne hnd2.1.2.2.2, succ_setVal_env_ne hnd2.1.2.2.1]; exact h20_0
  have h30_1 : fr3_0.env[1]? = some (some (.int len)) := by
    rw [succ_setVal_env_ne hnd2.2.1.2.2, succ_setVal_env_ne hnd2.2.1.2.1]; exact h20_1
  have h30_2 : fr3_0.env[2]? = some (some (.int enc)) := by
    rw [succ_setVal_env_ne hnd2.2.2.1.2, succ_setVal_env_ne hnd2.2.2.1.1]; exact h20_2
  have hmaFv : eFv = #[] ∧ (aFv.mapM (fun o => fr3_0.value o.value) : InterpM Env World (Array Value)) =
      pure #[.ptr e.addr, .int len, .int enc] := by
    unfold callArgsIs argVals at haFv; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at haFv
    obtain ⟨he, ha⟩ := haFv
    cases h : aFv.toList with | nil => simp [h] at ha | cons a0 t1 =>
    cases t1 with | nil => simp [h] at ha | cons a1 t2 =>
    cases t2 with | nil => simp [h] at ha | cons a2 t3 =>
    cases t3 with | cons _ _ => simp [h] at ha | nil =>
    simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
    have hArr : aFv = #[a0, a1, a2] := by have := congrArg List.toArray h; simpa using this
    exact ⟨he, by rw [hArr, Array.mapM_eq_mapM_toList]; simp [Frame.value, ha.1, ha.2.1, ha.2.2, h30_0, h30_1, h30_2]⟩
  obtain ⟨heFv, hmaFv⟩ := hmaFv; subst heFv
  have hfvatB : (bodyOf P fvatN).isSome = true := by
    cases h : bodyOf P fvatN with | none => unfold fromValidatedAbiTailOk at hfvatOk; simp [h] at hfvatOk | some _ => rfl
  have hFvRet := (fromValidatedAbiTail_sound (regionLen := regionLen) (creations := creations) (I := I)
    (addr := e.addr) (s := s) (w := w) (rest := { fr3_0 with work := [], pending := some ⟨.define vresN, #[]⟩ } :: rest)
    hfvatOk (by decide : 0 < 2 ^ 256) (by omega) hencLt hcFv).2
  have hN3_0 : Steps P (specHost regionLen creations) I ⟨fr3_0 :: rest⟩ s w
      ⟨(fr3_0.setVal vresN (.agg #[.ptr e.addr, .int len, .int enc])).succ :: rest⟩ s w :=
    steps_call_body_define
      ⟨h20B ▸ hnf, by show fr2_0.body.blocks[t3.block]? = _; rw [h20B, ht3B]; exact hnb3,
       by rw [← Array.getElem?_toList, hss3]; rfl, rfl⟩
      hmaFv hfvatB (by rw [succ_setVal_env_size, succ_setVal_env_size, h20Sz]; exact hvresNLt) h20Pend hFvRet
  have hN0to40 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr4_0 :: rest⟩ s w := by
    have h04 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr0_4 :: rest⟩ s w := by
      rw [← hfr0_4Eq]; exact .step hN0_0 (.step hN0_1 (.step hN0_2 hN0_3))
    rw [← hfr4_0Eq]; exact h04.trans (.step hN0_4 (.step hN0_5 (.step hN0_6 (.step hN0_7 (.single hBr4)))))
  have hN40to20 : Steps P (specHost regionLen creations) I ⟨fr4_0 :: rest⟩ s w ⟨fr2_0 :: rest⟩ s w := by
    rw [← hfr2_0Eq]; exact .step hN4_0 (hN4_1.trans (.step hN4_2 (.step hN4_3 (.step hN4_4 (.single hBr2)))))
  refine ⟨hoRet, fr0, s, w, (fr3_0.setVal vresN (.agg #[.ptr e.addr, .int len, .int enc])).succ, hEnt,
    hN0to40.trans (hN40to20.trans (.step hN2_0 (.step hN2_1 (.step hG3 hN3_0)))), ?_⟩
  exact atReturn_some_ds (fr := (fr3_0.setVal vresN (.agg #[.ptr e.addr, .int len, .int enc])).succ) (blk := nb3) (rr := rr3)
    (by simp only [fr3_0, fr2_2, fr2_1, Frame.setVal, Frame.succ, h20B]; exact hnf)
    (by simp only [fr3_0, fr2_2, fr2_1, Frame.setVal, Frame.succ, h20B, ht3B]; exact hnb3)
    (by simp only [fr3_0, fr2_2, fr2_1, Frame.setVal, Frame.succ]; rw [← Array.getElem?_toList, hss3]; rfl)
    htm3 rfl
    (by simp only [fr3_0, fr2_2, fr2_1, Frame.setVal, Frame.succ, h20Sess, fr2_0_raw, fr4_5, fr4_4, fr4_3, fr4_2, fr4_1, h40Sess, fr4_0_raw, fr0_8, fr0_7, fr0_6, fr0_5, h04Sess, fr0_4_raw, fr0_3, fr0_2, fr0_1, fr0, frame0])
    (by simp only [fr3_0, fr2_2, fr2_1, Frame.setVal, Frame.succ, h20Bor, fr2_0_raw, fr4_5, fr4_4, fr4_3, fr4_2, fr4_1, h40Bor, fr4_0_raw, fr0_8, fr0_7, fr0_6, fr0_5, h04Bor, fr0_4_raw, fr0_3, fr0_2, fr0_1, fr0, frame0])
    (by rw [hrr3V]; exact succ_setVal_env_self (fr := fr3_0) (by rw [succ_setVal_env_size, succ_setVal_env_size, h20Sz]; exact hvresNLt))

end Fe.Link2.DynString
