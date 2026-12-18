import Fe.Sonatina.Link2.DynStringStoreHelpers2
import Fe.Sonatina.Link2.ExecM

/-!
# Link 2 M5b Phase 2: `SolString::store` (`dynStringStore_sound`) and `dynStringStoreRec_sound`

Proves semantic soundness of `dynStringStoreOk` (`Fe.Sonatina.Link2.DynStringCheck`) for
`weth9::sol_string::SolString::store at (0: storage)` on both `U` (`ExecFunc`) and `N`
(`ReturnsTo` / `ExitsWith`), including the `stored_len` revert path, the `I.perm = false`
static-call exit path, the short (`len < 32`) and long (`32 ≤ len`) branches, and the
tail-zeroing loop (`startClear .. oldWords`).
-/

namespace Fe.Link2.DynString

open Ethereum Ethereum.EVM Fe Fe.IR Fe.Sem Fe.EVM Fe.Link2 Fe.Link2.Events
open Fe.Sonatina.H (HStmt HInst HTerm HFunc HBlock HModule HSection HEnv BOut FOut
  ExecBody ExecBlocks ExecFunc stepInst stepTerm evalOp bindVals align32 heapBudget)

/-! ## Section 1: Small Utilities -/

private theorem value_get_append {x y z : Value} {p1 p2 : List CellStep}
    (h1 : x.get p1 = .ok y) (h2 : y.get p2 = .ok z) :
    x.get (p1 ++ p2) = .ok z := by
  rw [Fe.Sem.Value.get_append, h1]; exact h2

private theorem steps_load_capField_path_ds {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v carrier fidx : ValueId} {pl : Fe.IR.Place} {md : ReadMode}
    {c : Nat} {path : List CellStep} {x : Value} {vi : ValueInfo} {ti si : TypeInfo} {ck : CapabilityKind} {sty : TypeId}
    {fs : Array FieldInfo} {fi : FieldInfo} {fields : Array Value} {fv : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.load pl md)⟩)
    (hplB : pl.base = .capabilityTarget carrier)
    (hplP : pl.path = #[.field fidx])
    (hcar : fr.env[carrier]? = some (some (.ref (.cell c path))))
    (hvi : fr.body.values[carrier]? = some vi)
    (hti : P.types[vi.ty]? = some ti) (htk : ti.kind = .capability ck sty)
    (hsi : P.types[sty]? = some si) (hsk : si.kind = .struct fs) (hfi : fs[fidx]? = some fi)
    (hc : s.cells[c]? = some (some x))
    (hgetPath : x.get path = .ok (.agg fields))
    (hfv : fields[fidx]? = some fv)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v fv).succ :: rest⟩ s w := by
  rcases pl with ⟨pb, pp, pty⟩
  dsimp only at hplB hplP; subst hplB hplP
  have hfts : fieldTys si = some (fs.map (·.ty)) := by simp [fieldTys, hsk]
  have hft : (fs.map (·.ty))[fidx]? = some fi.ty := by simp [hfi]
  have hvt : (fr.valueTy carrier : InterpM Fe.EVM.Env World TypeId) = pure vi.ty := by
    simp [Frame.valueTy, hvi, expectSome_some]
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell c path) sty [.field fidx] (.load v pty)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, Frame.value, hcar, hvt, expectSome_some, pure_bind,
      selectAccess, typeInfo, hti, htk, pinRef]
    rfl
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell c path) sty [.field fidx] (.load v pty)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v fv] } :: rest⟩ s w := by
    have hget : x.get (path ++ [CellStep.field fidx]) = .ok fv :=
      value_get_append hgetPath (by simp [Value.get, hfv])
    have hstTy : (stepTy P sty (.field fidx) : InterpM Fe.EVM.Env World TypeId) = pure fi.ty :=
      stepTy_field hsi (by rw [hfts]; simp [hft])
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep,
      hstTy, typeInfo, hsi, pinRef, afterPlace, loadRef,
      StateT.run_map, StateT.run_bind, readCell_run hc hget, pure_bind]
    rfl
  have h3 : StepTo P host I ⟨{ fr with work := [.define v fv] } :: rest⟩ s w
      ⟨(fr.setVal v fv).succ :: rest⟩ s w :=
    stepTo_define P host I hat.flags hat.block hat.stmt rfl hv
  exact .step h1 (.step h2 (.single h3))

private theorem yield_step_ds {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr caller : Frame} {blk nb1 : Block} {yv : Fe.IR.Operand}
    {val : Value} {resV : ValueId} {rest : List Frame} {s : InterpState} {w : World}
    (hfl : NoFlags fr.body) (hflC : NoFlags caller.body)
    (hblk : fr.body.blocks[fr.block]? = some blk)
    (hst : blk.statements[fr.stmt]? = none)
    (hw : fr.work = [])
    (htm : blk.terminator = .yield yv ⟨1, #[]⟩)
    (hyv : fr.env[yv.value]? = some (some val))
    (hnb1 : fr.body.blocks[1]? = some nb1) (hp1 : nb1.params = #[])
    (hpend : caller.pending = some ⟨.define resV, #[]⟩)
    (hnoSess : caller.sessions.any (·.1 == resV) = false)
    (hresV : resV < caller.env.size)
    (hblkC : ∃ blkC stC, caller.body.blocks[caller.block]? = some blkC ∧ blkC.statements[caller.stmt]? = some stC) :
    let suspended : Frame := { fr with block := 1, stmt := 0, work := [] }
    let caller' : Frame :=
      ({ caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }.setVal resV val).succ
    StepTo P host I ⟨fr :: caller :: rest⟩ s w ⟨caller' :: rest⟩ s w := by
  intro suspended caller'
  obtain ⟨blkC, stC, hblkC, hstC⟩ := hblkC
  have hflB := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) hfl (.beforeTerminator fr.block)
  have hflS := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) (fr := suspended) hfl (.blockStart 1)
  have hjump : (jump fr ⟨1, #[]⟩ : InterpM Fe.EVM.Env World Frame) = pure suspended := by
    simp [jump, hnb1, hp1, hflS, suspended]
  let c1 : Frame := { caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }
  have hdef : (c1.define resV val : InterpM Fe.EVM.Env World Frame) = pure (c1.setVal resV val) :=
    define_eq (fr := c1) hresV
  have hnxt : ((c1.setVal resV val).next : InterpM Fe.EVM.Env World Frame) = pure (c1.setVal resV val).succ :=
    next_eq (fr := c1.setVal resV val) hflC hblkC hstC
  unfold StepTo
  simp only [Sem.step, hblk, hst, hw, expectSome_some, pure_bind,
    StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hflB,
    StateT.run_pure, ExceptT.run_pure,
    execTerminator, htm, Frame.value, hyv, hpend, hnoSess, Bool.false_eq_true, ↓reduceIte,
    hjump]
  dsimp only [c1] at hdef hnxt
  simp only [hdef, pure_bind, hnxt, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  rfl

private theorem return_slide_steps_ds {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr cEnd : Frame} {blk : Block} {rest : List Frame} {s : InterpState} {w : World}
    (hfl : NoFlags fr.body) (hflC : NoFlags cEnd.body)
    (hblk : fr.body.blocks[fr.block]? = some blk)
    (hst : blk.statements[fr.stmt]? = none)
    (hw : fr.work = []) (hses : fr.sessions = #[]) (hbor : fr.borrows = #[])
    (htm : blk.terminator = .return none)
    (hpend : cEnd.pending = some ⟨.slide, #[]⟩)
    (hblkC : ∃ blkC stC, cEnd.body.blocks[cEnd.block]? = some blkC ∧ blkC.statements[cEnd.stmt]? = some stC) :
    Steps P host I ⟨fr :: cEnd :: rest⟩ s w ⟨{ cEnd with pending := none, work := [] }.succ :: rest⟩ s w := by
  obtain ⟨blkC, stC, hblkC, hstC⟩ := hblkC
  have hflB := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) hfl (.beforeTerminator fr.block)
  have hs1 : StepTo P host I ⟨fr :: cEnd :: rest⟩ s w
      ⟨{ cEnd with pending := none, work := [.storeBacks [], .finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hblk, hst, hw, expectSome_some, pure_bind,
      hflB,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      execTerminator, htm, hses, hbor, Array.isEmpty_empty, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hpend]
  have hs2 : StepTo P host I ⟨{ cEnd with pending := none, work := [.storeBacks [], .finish] } :: rest⟩ s w
      ⟨{ cEnd with pending := none, work := [.finish] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hblkC, expectSome_some, pure_bind, stepWork,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  have hs3 : StepTo P host I ⟨{ cEnd with pending := none, work := [.finish] } :: rest⟩ s w
      ⟨{ cEnd with pending := none, work := [] }.succ :: rest⟩ s w := by
    unfold StepTo
    have hnxt := next_eq (ρ := Fe.EVM.Env) (σ := World) (fr := { cEnd with pending := none, work := [.finish] }) hflC hblkC hstC
    simp only [Sem.step, hblkC, expectSome_some, pure_bind, stepWork, hnxt,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    rfl
  exact .step hs1 (.step hs2 (.step hs3 (.refl _ _ _)))

private theorem ite_some_none_eq_some {α : Type} {c : Bool} {a b : α}
    (h : (if c = true then some a else none) = some b) : c = true ∧ a = b := by
  cases hc : c <;> simp [hc] at h; exact ⟨rfl, h⟩

/-- Generalization of `dynStringSpanRefN_sound` to arbitrary cell path `path : List CellStep`
    (needed for `ValRel G s (.snap .dynString) (.ref (.cell c0 path)) h`). -/
private theorem dynStringSpanRefN_path_sound {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {caller : Frame} {resV : ValueId} {c0 addr len enc : Nat}
    {path : List CellStep} {x : Value}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : dynStringSpanRefNOk P gN = true)
    (haddrLt : addr + 32 < 2 ^ 256)
    (hc0 : s.cells[c0]? = some (some x))
    (hgetPath : x.get path = .ok (.agg #[.ptr addr, .int len, .int enc]))
    (hpend : caller.pending = some ⟨.define resV, #[]⟩)
    (hnoSess : caller.sessions.any (·.1 == resV) = false)
    (hresV : resV < caller.env.size)
    (hflC : NoFlags caller.body)
    (hblkC : ∃ blk st, caller.body.blocks[caller.block]? = some blk ∧ blk.statements[caller.stmt]? = some st) :
    ∃ (rt : RootInfo) (suspended : Frame),
      let s1 : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr (addr + 32), .int len])), tys := s.tys.push rt.ty }
      let caller' : Frame := ({ caller with pending := none, sessions := caller.sessions.push (resV, suspended, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ
      (∃ fr0, EnterOk P (specHost regionLen creations) I gN #[.ref (.cell c0 path)] #[] s w fr0 s w ∧
        Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s w ⟨caller' :: rest⟩ s1 w) ∧
      (∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
        cEnd.pending = some ⟨.slide, #[]⟩ →
        NoFlags cEnd.body →
        (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
        Steps P (specHost regionLen creations) I ⟨suspended :: cEnd :: restE⟩ sE wE
          ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) := by
  unfold dynStringSpanRefNOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨_, hbody⟩ := hok
  cases hbN : bodyOf P gN with | none => simp [hbN] at hbody | some body =>
  rw [hbN] at hbody; dsimp only at hbody
  simp only [Bool.and_eq_true, beq_iff_eq] at hbody
  obtain ⟨⟨hsb, _⟩, hblks⟩ := hbody
  cases h0 : body.blocks[0]? with | none => simp [h0] at hblks | some nb0 =>
  cases h1 : body.blocks[1]? with | none => simp [h0, h1] at hblks | some nb1 =>
  rw [h0, h1] at hblks; dsimp only at hblks
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
  obtain ⟨⟨_, hp1⟩, hnb⟩ := hblks
  split at hnb; swap; · cases hnb
  rename_i sid0 vPtr pl0 m0 sid1 v32 c32 sid2 vOff csOff offN aOff eOff
    sid3 vLen pl1 m1 sid4 vSl csFrp frpN aFrp eFrp yv resT sidE acc hss0 htm0 hss1 htm1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Array.isEmpty_iff, and_assoc] at hnb
  obtain ⟨hvPtrLt, hv32Lt, hvOffLt, hvLenLt, hvSlLt, hvPtr0, hv320, hv32Ptr, hvOff0, hvOffPtr,
    hvLen0, hvLenOff, hvSl0, hcap0, hcap1, hpl0B, hpl0P, hc32, hoffOk, haOff,
    hpl1B, hpl1P, hfrpOk, haFrp, hyvV, hresB, hresA, haccV⟩ := hnb
  subst acc
  have hfl : NoFlags body := by unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb; exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv0Lt : 0 < body.values.size := by unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hent0 := enterSimpleBody1 (P := P) (host := specHost regionLen creations) (I := I)
    (s := s) (w := w) (v0 := .ref (.cell c0 path)) hbN hsb (fun i _ hi => by simp at hi; subst hi; exact ⟨.cell c0 path, rfl⟩)
  let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ref (.cell c0 path))
  have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell c0 path))) := by simp [fr0, Frame.setVal, frame0, hv0Lt]
  have hSt0 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0, .define vPtr (.load pl0 m0)⟩, ⟨sid1, .define v32 (.const c32)⟩,
        ⟨sid2, .define vOff (.call csOff offN aOff eOff)⟩, ⟨sid3, .define vLen (.load pl1 m1)⟩,
        ⟨sid4, .define vSl (.call csFrp frpN aFrp eFrp)⟩][k]? = some st_k) → nb0.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  obtain ⟨viC0, tiC0, siC0, ck0, sty0, flds0, fty0, hviC0, htiC0, htkC0, hsiC0, hskC0, hfld0⟩ := hasCapFieldDS_spec hcap0
  have hpl0B' : pl0.base = .capabilityTarget 0 := by
    cases hb : pl0.base with
    | capabilityTarget k =>
      have hk : k = 0 := beq_iff_eq.mp (by rw [hb] at hpl0B; exact hpl0B)
      rw [hk]
    | _ => rw [hb] at hpl0B; cases hpl0B
  have hpl0P' : pl0.path = #[.field 0] := by
    unfold projFieldIs at hpl0P
    cases h : pl0.path.toList with
    | nil => rw [h] at hpl0P; cases hpl0P
    | cons st tl =>
      cases tl with
      | cons _ _ => rw [h] at hpl0P; simp at hpl0P
      | nil =>
        cases st with
        | field k =>
          rw [h] at hpl0P
          have hk : k = 0 := beq_iff_eq.mp (by simpa [List.beq, BEq.beq, instBEqStep.beq] using hpl0P)
          exact Array.toList_inj.mp (by rw [h, hk])
        | _ => rw [h] at hpl0P; simp [List.beq, BEq.beq, instBEqStep.beq] at hpl0P
  have hS0 : Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s w
      ⟨(fr0.setVal vPtr (.ptr addr)).succ :: caller :: rest⟩ s w :=
    steps_load_capField_path_ds (fields := #[.ptr addr, .int len, .int enc]) (fv := .ptr addr)
      ⟨hfl, by simp [fr0, frame0, hentb, h0], hSt0 0 _ rfl, rfl⟩
      hpl0B' hpl0P' hfr0_0 hviC0 htiC0 htkC0 hsiC0 hskC0 hfld0 hc0 hgetPath rfl (by simp [fr0, frame0, hvPtrLt])
  let fr1 := (fr0.setVal vPtr (.ptr addr)).succ
  have hS1 : StepTo P (specHost regionLen creations) I ⟨fr1 :: caller :: rest⟩ s w
      ⟨(fr1.setVal v32 (.int 32)).succ :: caller :: rest⟩ s w :=
    step_define_constInt ⟨hfl, by simp [fr1, fr0, frame0, hentb, h0], hSt0 1 _ rfl, rfl⟩
      (by decide : 32 < 2 ^ 256) (sconstInt?_to_is hc32) (by simp [fr1, fr0, frame0, hv32Lt])
  let fr2 := (fr1.setVal v32 (.int 32)).succ
  obtain ⟨heOff, hmaOff⟩ := mapM_args_2_ds (fr := fr2) haOff
    (by rw [succ_setVal_env_ne hv32Ptr.symm]; exact succ_setVal_env_self (fr := fr0) (by simp [fr0, frame0, hvPtrLt]))
    (succ_setVal_env_self (fr := fr1) (by simp [fr1, fr0, frame0, hv32Lt]))
  subst heOff
  have hS2 : Steps P (specHost regionLen creations) I ⟨fr2 :: caller :: rest⟩ s w
      ⟨(fr2.setVal vOff (.ptr (addr + 32))).succ :: caller :: rest⟩ s w := by
    have h := step_call_ptrOffsetBytes_ds (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (fr := fr2) (rest := caller :: rest) (s := s) (w := w)
      ⟨hfl, by simp [fr2, fr1, fr0, frame0, hentb, h0], hSt0 2 _ rfl, rfl⟩
      hmaOff hoffOk (by omega) (by decide) (by simp [fr2, fr1, fr0, frame0, hvOffLt])
    rw [Nat.mod_eq_of_lt haddrLt] at h; exact h
  let fr3 := (fr2.setVal vOff (.ptr (addr + 32))).succ
  obtain ⟨viC1, tiC1, siC1, ck1, sty1, flds1, fty1, hviC1, htiC1, htkC1, hsiC1, hskC1, hfld1⟩ := hasCapFieldDS_spec hcap1
  have hpl1B' : pl1.base = .capabilityTarget 0 := by
    cases hb : pl1.base with
    | capabilityTarget k =>
      have hk : k = 0 := beq_iff_eq.mp (by rw [hb] at hpl1B; exact hpl1B)
      rw [hk]
    | _ => rw [hb] at hpl1B; cases hpl1B
  have hpl1P' : pl1.path = #[.field 1] := by
    unfold projFieldIs at hpl1P
    cases h : pl1.path.toList with
    | nil => rw [h] at hpl1P; cases hpl1P
    | cons st tl =>
      cases tl with
      | cons _ _ => rw [h] at hpl1P; simp at hpl1P
      | nil =>
        cases st with
        | field k =>
          rw [h] at hpl1P
          have hk : k = 1 := beq_iff_eq.mp (by simpa [List.beq, BEq.beq, instBEqStep.beq] using hpl1P)
          exact Array.toList_inj.mp (by rw [h, hk])
        | _ => rw [h] at hpl1P; simp [List.beq, BEq.beq, instBEqStep.beq] at hpl1P
  have hS3 : Steps P (specHost regionLen creations) I ⟨fr3 :: caller :: rest⟩ s w
      ⟨(fr3.setVal vLen (.int len)).succ :: caller :: rest⟩ s w :=
    steps_load_capField_path_ds (fields := #[.ptr addr, .int len, .int enc]) (fv := .int len)
      ⟨hfl, by simp [fr3, fr2, fr1, fr0, frame0, hentb, h0], hSt0 3 _ rfl, rfl⟩
      hpl1B' hpl1P' (by rw [succ_setVal_env_ne hvOff0.symm, succ_setVal_env_ne hv320.symm, succ_setVal_env_ne hvPtr0.symm]; exact hfr0_0)
      hviC1 htiC1 htkC1 hsiC1 hskC1 hfld1 hc0 hgetPath rfl (by simp [fr3, fr2, fr1, fr0, frame0, hvLenLt])
  let fr4_raw := (fr3.setVal vLen (.int len)).succ
  obtain ⟨fr4, hfr4Eq, _, h4B, h4Blk, h4St, h4W, _, _, h4Sz, h4Env, h4Sess, h4Bor, _⟩ :=
    frame_seal_ds (fr := fr4_raw) (f := gN) (b := body) (blk := 0) (st := 4) (rs := fr4_raw.roots) (n := body.values.size)
      rfl rfl hentb rfl rfl rfl rfl (by simp only [fr4_raw, fr3, fr2, fr1, fr0, succ_setVal_env_size, setVal_env_size, frame0, Array.size_replicate])
  have h4SessE : fr4.sessions = #[] := by rw [h4Sess]; rfl
  have h4BorE : fr4.borrows = #[] := by rw [h4Bor]; rfl
  obtain ⟨heFrp, hmaFrp⟩ := mapM_args_2_ds (fr := fr4) haFrp
    (by rw [h4Env, succ_setVal_env_ne hvLenOff.symm]; exact succ_setVal_env_self (fr := fr2) (by simp only [fr2, fr1, fr0, succ_setVal_env_size, setVal_env_size, frame0, Array.size_replicate]; exact hvOffLt)) (by rw [h4Env]; exact succ_setVal_env_self (fr := fr3) (by simp only [fr3, fr2, fr1, fr0, succ_setVal_env_size, setVal_env_size, frame0, Array.size_replicate]; exact hvLenLt))
  subst heFrp
  have hfrpBodySome : (nBodyOf P frpN).isSome = true := by
    unfold memSliceFromRawPartsRefOk Fe.Link2.fromRawPartsNOk at hfrpOk
    cases hbn : nBodyOf P frpN <;> simp [hbn] at hfrpOk ⊢
  obtain ⟨rt, suspFrp, ⟨frFrp0, hentFrp, hstepsFrp⟩, hslideFrp⟩ :=
    Fe.Link2.fromRawPartsN_sound (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (caller := { fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ }) (resV := vSl)
      (addr := addr + 32) (len := len) (s := s) (w := w) (rest := caller :: rest)
      hfrpOk rfl (by simp [h4SessE]) (by rw [show ({ fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ } : Frame).env.size = fr4.env.size from rfl, h4Sz]; exact hvSlLt)
      (h4B ▸ hfl) ⟨nb0, _, by rw [show ({ fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ } : Frame).body = body from h4B, show ({ fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ } : Frame).block = 0 from h4Blk]; exact h0, by rw [show ({ fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ } : Frame).stmt = 4 from h4St]; exact hSt0 4 _ rfl⟩
  have hS4 := steps_call_proj_yield
    ⟨h4B ▸ hfl, by rw [h4B, h4Blk]; exact h0, by rw [h4St]; exact hSt0 4 _ rfl, h4W⟩
    hmaFrp hfrpBodySome hentFrp hstepsFrp
  let fr5 : Frame := ({ fr4 with work := [], pending := none, sessions := #[(vSl, suspFrp, #[])] }.setVal vSl (.ref (.cell s.cells.size []))).succ
  have hfr5Eq : ({ { fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ } with
      pending := none, sessions := ({ fr4 with work := [], pending := some ⟨.define vSl, #[]⟩ }).sessions.push (vSl, suspFrp, #[]) }.setVal vSl (.ref (.cell s.cells.size []))).succ = fr5 := by
    simp only [fr5, h4SessE]; rfl
  rw [hfr5Eq] at hS4
  have hresTEq : resT = ⟨1, #[]⟩ := by cases resT; simp only [Successor.mk.injEq]; exact ⟨hresB, hresA⟩
  have hSt0End : nb0.statements[5]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
  have hyield := yield_step_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr5) (caller := caller) (blk := nb0) (nb1 := nb1) (yv := yv)
    (val := .ref (.cell s.cells.size [])) (resV := resV) (rest := rest)
    (s := { s with cells := s.cells.push (some (.agg #[.ptr (addr + 32), .int len])), tys := s.tys.push rt.ty }) (w := w)
    (by simp only [fr5, Frame.setVal, Frame.succ, h4B]; exact hfl) hflC
    (by simp only [fr5, Frame.setVal, Frame.succ, h4B, h4Blk, h0])
    (by simp only [fr5, Frame.setVal, Frame.succ, h4St]; exact hSt0End) rfl (by rw [htm0, hresTEq])
    (by rw [hyvV]; exact succ_setVal_env_self (fr := { fr4 with work := [], pending := none, sessions := #[(vSl, suspFrp, #[])] }) (by rw [show ({ fr4 with work := [], pending := none, sessions := #[(vSl, suspFrp, #[])] } : Frame).env.size = fr4.env.size from rfl, h4Sz]; exact hvSlLt))
    (by simp only [fr5, Frame.setVal, Frame.succ, h4B, h1]) hp1 hpend hnoSess hresV hblkC
  have hS03 : Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s w ⟨fr4 :: caller :: rest⟩ s w := by
    rw [← hfr4Eq]; exact hS0.trans (.step hS1 (hS2.trans hS3))
  refine ⟨rt, { fr5 with block := 1, stmt := 0, work := [] },
    ⟨fr0, hent0, hS03.trans (hS4.trans (.single hyield))⟩, ?_⟩
  intro cEnd sE wE restE hpEnd hflE hblkE
  let suspSpan : Frame := { fr5 with block := 1, stmt := 0, work := [] }
  have hSt1_0 : nb1.statements[0]? = some ⟨sidE, .end vSl⟩ := by rw [← Array.getElem?_toList, hss1]; rfl
  have hSt1End : nb1.statements[1]? = none := by rw [← Array.getElem?_toList, hss1]; rfl
  have hspB : suspSpan.body = body := by simp only [suspSpan, fr5, Frame.setVal, Frame.succ, h4B]
  have hatEnd : AtStmt suspSpan nb1 ⟨sidE, .end vSl⟩ :=
    ⟨hspB ▸ hfl, by rw [hspB]; exact h1, hSt1_0, rfl⟩
  have hstEnd := steps_end_session (P := P) (host := specHost regionLen creations) (I := I)
    hatEnd (by simp only [suspSpan, fr5, Frame.setVal, Frame.succ])
    (hslideFrp { suspSpan with sessions := #[], pending := some ⟨.slide, #[]⟩ } sE wE (cEnd :: restE) rfl
      (by rw [show ({ suspSpan with sessions := #[], pending := some ⟨.slide, #[]⟩ } : Frame).body = body from hspB]; exact hfl)
      ⟨nb1, _, by rw [show ({ suspSpan with sessions := #[], pending := some ⟨.slide, #[]⟩ } : Frame).body = body from hspB]; exact h1, hSt1_0⟩)
  let suspDone : Frame := { suspSpan with sessions := #[], pending := none, work := [] }.succ
  have hretSlide := return_slide_steps_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := suspDone) (cEnd := cEnd) (blk := nb1) (rest := restE) (s := sE) (w := wE)
    (by simp only [suspDone, Frame.succ, hspB]; exact hfl) hflE
    (by simp only [suspDone, Frame.succ, hspB]; exact h1)
    hSt1End rfl rfl (by simp only [suspDone, suspSpan, fr5, Frame.setVal, Frame.succ, h4BorE])
    htm1 hpEnd hblkE
  exact hstEnd.trans hretSlide

private theorem skipEmptyJumps_exec {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {st : Fe.Sonatina.H.State} {o : FOut} :
    ∀ {fuel prev bid prevOut bidOut : Nat},
      skipEmptyJumps f fuel prev bid = some (prevOut, bidOut) →
      ExecBlocks S I f env (some prev) bid st o →
      ExecBlocks S I f env (some prevOut) bidOut st o
  | 0, prev, bid, prevOut, bidOut, hsk, hrun => by
    simp only [skipEmptyJumps, Option.some.injEq, Prod.mk.injEq] at hsk
    obtain ⟨rfl, rfl⟩ := hsk; exact hrun
  | k + 1, prev, bid, prevOut, bidOut, hsk, hrun => by
    unfold skipEmptyJumps at hsk
    obtain ⟨blk, hblk, hsk1⟩ := Option.bind_eq_some_iff.mp hsk
    split at hsk1
    · rename_i hpb
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hpb
      cases ht : blk.term with
      | base bt =>
        cases bt with
        | jump nxt =>
          rw [ht] at hsk1
          obtain ⟨bo, hbm, hres⟩ := hblocks_step_body hblk hpb.1 hrun
          rw [hpb.2] at hbm
          have hbo := hbody_nil_eq hbm; subst hbo; dsimp only at hres
          exact skipEmptyJumps_exec hsk1 (hblocks_jump_next_ds ht hres)
        | _ =>
          rw [ht] at hsk1; simp only [Option.some.injEq, Prod.mk.injEq] at hsk1
          obtain ⟨rfl, rfl⟩ := hsk1; exact hrun
      | _ =>
        rw [ht] at hsk1; simp only [Option.some.injEq, Prod.mk.injEq] at hsk1
        obtain ⟨rfl, rfl⟩ := hsk1; exact hrun
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsk1
      obtain ⟨rfl, rfl⟩ := hsk1; exact hrun

private theorem nodup_ne_ds {α : Type} {l : List α} {i j : Nat} {a b : α}
    (hnd : l.Nodup) (hi : l[i]? = some a) (hj : l[j]? = some b) (hne : i ≠ j) : a ≠ b := by
  intro hab; subst hab
  have h1 := List.getElem?_eq_some_iff.mp hi
  have h2 := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hiLt, rfl⟩ := h1; obtain ⟨hjLt, hEq⟩ := h2
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have := @hinj ⟨i, hiLt⟩ ⟨j, hjLt⟩ hEq.symm
  exact hne (congrArg Fin.val this)

private theorem objs_lt_cells_ds {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    (hrel : StRel G s w st) : ∀ e ∈ G.objs, e.cell < s.cells.size := fun e he => by
  obtain ⟨x, hx, _⟩ := hrel.objs.cell e he
  exact (Array.getElem?_eq_some_iff.mp hx).1

private theorem stRel_pushCell_fresh_ds {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {val : Option Value} {ty : TypeId} (hrel : StRel G s w st) :
    StRel G { s with cells := s.cells.push val, tys := s.tys.push ty } w st := by
  have hck : CellsKeep s.cells.size s { s with cells := s.cells.push val, tys := s.tys.push ty } :=
    ⟨by simp,
     fun i hi _ => by rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi],
     fun _ he _ => (List.not_mem_nil he).elim,
     fun i hi x hx => ⟨x, by rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi]; exact hx⟩⟩
  exact hrel.keepCells hck

private theorem cellsKeep_pushCell_none_ds {n : Nat} {s s1 : InterpState} {G G1 : W} {ty : TypeId}
    (hck : CellsKeep n s s1 G G1) (hn : n ≤ s1.cells.size)
    (_ : ∀ e ∈ G1.objs, e.cell < s1.cells.size) :
    CellsKeep n s { s1 with cells := s1.cells.push none, tys := s1.tys.push ty } G G1 :=
  ⟨by simpa using Nat.le_trans hck.1 (Nat.le_succ _),
   fun i hi hok => by
     have hlt := Nat.lt_of_lt_of_le hi hn
     rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
     exact hck.2.1 i hi hok,
   hck.2.2.1,
   fun i hi x hx => by
     have hlt := Nat.lt_of_lt_of_le hi hn
     obtain ⟨x', hx'⟩ := hck.2.2.2 i hi x hx
     exact ⟨x', by rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]; exact hx'⟩⟩

private theorem cellsKeep_pushCell_some_ds {n : Nat} {s s1 : InterpState} {G G1 : W} {v : Value} {ty : TypeId}
    (hck : CellsKeep n s s1 G G1) (hn : n ≤ s1.cells.size)
    (_ : ∀ e ∈ G1.objs, e.cell < s1.cells.size) :
    CellsKeep n s { s1 with cells := s1.cells.push (some v), tys := s1.tys.push ty } G G1 :=
  ⟨by simpa using Nat.le_trans hck.1 (Nat.le_succ _),
   fun i hi hok => by
     have hlt := Nat.lt_of_lt_of_le hi hn
     rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
     exact hck.2.1 i hi hok,
   hck.2.2.1,
   fun i hi x hx => by
     have hlt := Nat.lt_of_lt_of_le hi hn
     obtain ⟨x', hx'⟩ := hck.2.2.2 i hi x hx
     exact ⟨x', by rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]; exact hx'⟩⟩

private theorem cellsKeep_trans_empty_ds {n : Nat} {s0 s1 s2 : InterpState} {G : W}
    (h1 : CellsKeep n s0 s1 G G) (h2 : CellsKeep s1.cells.size s1 s2 {} {}) (hn : n ≤ s1.cells.size) :
    CellsKeep n s0 s2 G G :=
  ⟨Nat.le_trans h1.1 h2.1,
   fun i hi hok => (h2.2.1 i (Nat.lt_of_lt_of_le hi hn) (.inr fun ⟨_, hm, _⟩ => nomatch hm)).trans (h1.2.1 i hi hok),
   h1.2.2.1,
   fun i hi x hx => by
     obtain ⟨x1, hx1⟩ := h1.2.2.2 i hi x hx
     exact h2.2.2.2 i (Nat.lt_of_lt_of_le hi hn) x1 hx1⟩

private theorem stRel_sstore_ds {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {I : ExecutionEnv} {slot val : Nat} (hrel : StRel G s w st) :
    StRel G s (stored I w slot val)
      { st with world := { st.world with
          accounts := storeWord I.codeOwner st.world.accounts (UInt256.ofNat slot) (UInt256.ofNat val) } } :=
  hrel.setWorld (by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hrel.world
    exact ⟨by simp [stored, h1], h2, h3, h4, h5⟩) rfl rfl rfl

private theorem cellsKeep_setCell_fresh_ds {n c : Nat} {s s1 : InterpState} {G G1 : W} {v : Value}
    (hck : CellsKeep n s s1 G G1) (hc : n ≤ c) (_ : c < s1.cells.size)
    (_ : ∀ e ∈ G1.objs, e.cell < n) :
    CellsKeep n s { s1 with cells := s1.cells.set! c (some v) } G G1 :=
  ⟨by simpa [Array.size_set!] using hck.1,
   fun i hi hok => by
     have hne : c ≠ i := by omega
     simpa [Array.set!, Array.getElem?_setIfInBounds, hne] using hck.2.1 i hi hok,
   hck.2.2.1,
   fun i hi x hx => by
     have hne : c ≠ i := by omega
     obtain ⟨x', hx'⟩ := hck.2.2.2 i hi x hx
     exact ⟨x', by simpa [Array.set!, Array.getElem?_setIfInBounds, hne] using hx'⟩⟩

private theorem stRel_setCell_fresh_ds {n c : Nat} {G : W} {s : InterpState} {w : World}
    {st : Fe.Sonatina.H.State} {v : Value}
    (hrel : StRel G s w st) (hc : n ≤ c) (hobj : ∀ e ∈ G.objs, e.cell < n) :
    StRel G { s with cells := s.cells.set! c (some v) } w st :=
  hrel.cellsAgree fun e he => by
    have hne : c ≠ e.cell := by have := hobj e he; omega
    simp [Array.set!, hne]

private theorem succ_rootK_ds {fr : Frame} {k : Nat} {r : Option Ref}
    (hr : fr.roots[k]? = some r) :
    fr.succ.roots[k]? = some r := hr

private theorem succ_setVal_rootK_ds {fr : Frame} {k : Nat} {rt : RootInfo} {v : ValueId} {x : Value} {r : Option Ref}
    (hrt : fr.body.roots[k]? = some rt) (hslot : isRootSlot rt = true)
    (hr : fr.roots[k]? = some r) :
    ((fr.setVal v x).succ).roots[k]? = some r := by
  have hlt1 : k < fr.roots.size := (Array.getElem?_eq_some_iff.mp hr).1
  have hlt2 : k < fr.body.roots.size := (Array.getElem?_eq_some_iff.mp hrt).1
  have hrk : fr.roots[k]'hlt1 = r := by
    have := Array.getElem?_eq_getElem hlt1; rw [hr] at this; exact Option.some.inj this.symm
  have hbk : fr.body.roots[k]'hlt2 = rt := by
    have := Array.getElem?_eq_getElem hlt2; rw [hrt] at this; exact Option.some.inj this.symm
  have hltz : k < (fr.roots.zip fr.body.roots).size := by simp [hlt1, hlt2]
  show ((fr.roots.zip fr.body.roots).map _)[k]? = some r
  rw [Array.getElem?_map, Array.getElem?_eq_getElem hltz]
  simp only [Option.map_some, Array.getElem_zip, hrk, hbk]
  unfold isRootSlot at hslot
  cases h : rt.kind <;> simp [h] at hslot ⊢

private theorem setVal_rootK_ds {fr : Frame} {k : Nat} {rt : RootInfo} {v : ValueId} {x : Value} {r : Option Ref}
    (hrt : fr.body.roots[k]? = some rt) (hslot : isRootSlot rt = true)
    (hr : fr.roots[k]? = some r) :
    (fr.setVal v x).roots[k]? = some r :=
  succ_setVal_rootK_ds (x := x) hrt hslot hr

private theorem isU256Val_ty_ds {P : Program} {b : Body} {v : ValueId}
    (h : isU256Val P b v = true) :
    ∃ vi ti, b.values[v]? = some vi ∧ P.types[vi.ty]? = some ti ∧ ti.kind = .int 256 false :=
  isU256Val_spec h

private theorem isU256Val_ty_bang_ds {P : Program} {b : Body} {v : ValueId}
    (h : isU256Val P b v = true) :
    isIntTy P b.values[v]!.ty 256 false = true := by
  unfold isU256Val at h
  cases hv : b.values[v]? with
  | none => simp [hv] at h
  | some vi =>
    rw [hv] at h
    have hlt := (Array.getElem?_eq_some_iff.mp hv).1
    have hEq : b.values[v]! = vi := by
      rw [getElem!_pos b.values v hlt]
      exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hv)
    rw [hEq]; exact h

private theorem step_define_constInt_ds {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {c : SConst} {n : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.const c)⟩)
    (hc : sconstInt? P c = some n) (hn : n < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int n)).succ :: rest⟩ s w :=
  step_define_constInt hat hn (sconstInt?_to_is hc) hv

private theorem step_define_u256_bitAnd_ds {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {l r : Fe.IR.Operand} {a b : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary .bitAnd l r)⟩)
    (hl : fr.env[l.value]? = some (some (.int a)))
    (hr : fr.env[r.value]? = some (some (.int b)))
    (htu : isU256Val P fr.body l.value = true)
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int (a &&& b))).succ :: rest⟩ s w :=
  step_define_u256_bin hat hl hr htu (binaryValue_u256_bitAnd (isU256Val_ty_bang_ds htu) ha hb) hv

private theorem step_define_u256_bitOr_ds {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {l r : Fe.IR.Operand} {a b : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary .bitOr l r)⟩)
    (hl : fr.env[l.value]? = some (some (.int a)))
    (hr : fr.env[r.value]? = some (some (.int b)))
    (htu : isU256Val P fr.body l.value = true)
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int (a ||| b))).succ :: rest⟩ s w :=
  step_define_u256_bin hat hl hr htu (binaryValue_u256_bitOr (isU256Val_ty_bang_ds htu) ha hb) hv

private theorem step_define_u256_mulWrap_le_ds {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {l r : Fe.IR.Operand} {a b : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.mul .wrapping) l r)⟩)
    (hl : fr.env[l.value]? = some (some (.int a)))
    (hr : fr.env[r.value]? = some (some (.int b)))
    (htu : isU256Val P fr.body l.value = true)
    (hlt : a * b < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int ((a * b : Nat) : Int))).succ :: rest⟩ s w :=
  step_define_u256_bin hat hl hr htu (by
    rw [binaryValue_u256_mulWrap (isU256Val_ty_bang_ds htu), Nat.mod_eq_of_lt hlt]) hv

private theorem step_define_u256_addWrap_le_ds {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {l r : Fe.IR.Operand} {a b : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.add .wrapping) l r)⟩)
    (hl : fr.env[l.value]? = some (some (.int a)))
    (hr : fr.env[r.value]? = some (some (.int b)))
    (htu : isU256Val P fr.body l.value = true)
    (hlt : a + b < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int ((a + b : Nat) : Int))).succ :: rest⟩ s w :=
  step_define_u256_bin hat hl hr htu (by
    rw [binaryValue_u256_addWrap (isU256Val_ty_bang_ds htu), Nat.mod_eq_of_lt hlt]) hv

/-- Single-`rest` version of `steps_store_solStringEntry`. -/
private theorem steps_store_solStringEntry_at {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {keyV : ValueId}
    {pl : Fe.IR.Place} {op : Fe.IR.Operand} {entry0 : EntryLocate} {payTy : TypeId}
    {slot key locSlot val : Nat} {rest : List Frame} {s s' : InterpState} {w : World}
    (info : SolStringStorageInfo P fr.body 0 payTy)
    (hat : AtStmt fr blk ⟨sid, .store pl op⟩)
    (hpend : fr.pending = none)
    (hplB : pl.base = .capabilityTarget 0) (hplP : pl.path.toList = [.field 0, .entry keyV])
    (hplTy : isIntTy P pl.ty 256 false = true)
    (hent : fr.body.entries.find? (·.collection == payTy) = some entry0)
    (hsp : entry0.space = some .storage) (hcod : entry0.codec = none)
    (hpinE : P.types[entry0.entryTy]?.map (·.pinned) = some none)
    (h0 : fr.env[0]? = some (some (.ref (.host .storage slot none))))
    (hslot : slot < 2 ^ 256)
    (hkey : fr.env[keyV]? = some (some (.int key)))
    (hop : fr.env[op.value]? = some (some (.int val)))
    (hvalLt : val < 2 ^ 256)
    (hperm : I.perm = true)
    (hlocBody : (bodyOf P entry0.locate).isSome = true)
    (hlocRet : ReturnsTo P (specHost regionLen creations) I entry0.locate
      #[.ref (.host .storage slot none), .int slot, .int key] #[]
      ({ fr with work := [.located entry0 .storage [] (.store pl.ty (.int val))], pending := some ⟨.item, #[]⟩ } :: rest)
      s w (.agg #[.int locSlot, .int 0]) s' w) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨fr.succ :: rest⟩ s' (stored I w locSlot val) := by
  obtain ⟨ti, hti, htk⟩ := isIntTy_spec hplTy
  have hs1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.host .storage slot none) info.sty [.field 0, .entry keyV] (.store pl.ty (.int val))] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, hplB, hplP, Frame.value, h0, hop,
      Frame.valueTy, info.hvi, selectAccess, typeInfo, info.hti, info.hck, info.pinRef_sty slot,
      expectSome_some, map_pure, pure_bind, 
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  have hsWalk : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.walk (.host .storage slot none) info.sty [.field 0, .entry keyV] (.store pl.ty (.int val))] } :: rest⟩ s w
      ⟨{ fr with work := [.call entry0.locate #[.ref (.host .storage slot none), .int slot, .int key],
                          .located entry0 .storage [] (.store pl.ty (.int val))] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      info.walkPlain_field0 (fr := { fr with work := _ }) hslot, hent, Frame.value, hkey,
      List.cons_append, List.nil_append,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
  obtain ⟨bLoc, hbLoc⟩ := Option.isSome_iff_exists.mp hlocBody
  obtain ⟨fnLoc, oLoc, pLoc, dLoc, rLoc, hfnLoc, hfkLoc⟩ := bodyOf_func_kind hbLoc
  let callerLoc : Frame := { fr with work := [.located entry0 .storage [] (.store pl.ty (.int val))], pending := some ⟨.item, #[]⟩ }
  obtain ⟨frLoc0, sLoc0, wLoc0, frLocRet, hEntLoc, hStepsLoc, hRetLoc⟩ := hlocRet
  have hsPush : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.call entry0.locate #[.ref (.host .storage slot none), .int slot, .int key],
                          .located entry0 .storage [] (.store pl.ty (.int val))] } :: rest⟩ s w
      ⟨frLoc0 :: callerLoc :: rest⟩ sLoc0 wLoc0 := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, hfnLoc, hfkLoc,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
    unfold EnterOk at hEntLoc
    rw [hEntLoc]
    simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map]
    rfl
  have hpinE' : pinRef P entry0.entryTy (.host .storage locSlot none) = .host .storage locSlot none := by
    dsimp only [pinRef]
    rw [pinnedSpace_storage (by
      cases h : P.types[entry0.entryTy]? with
      | none => trivial
      | some ti => rw [h] at hpinE; simp at hpinE; exact .inl hpinE)]
  have hsDeliver : StepTo P (specHost regionLen creations) I
      ⟨frLocRet :: callerLoc :: rest⟩ s' w
      ⟨{ fr with work := [.walk (.host .storage locSlot none) entry0.entryTy [] (.store pl.ty (.int val))] } :: rest⟩ s' w := by
    rcases hRetLoc with ⟨hwR, hsesR, hborR, hflR, blkR, retR, hblkR, hstR, htmR, hrvR⟩
    unfold StepTo
    simp only [Sem.step, hblkR, hstR, hwR, expectSome_some, pure_bind, execTerminator,
      hsesR, hborR, Array.isEmpty_empty, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, ExceptT.run_bind, hflR]
    cases retR with
    | none => simp [RetVal, unitValue] at hrvR
    | some rOp =>
      simp only [RetVal] at hrvR
      simp only [htmR, Frame.value, hrvR, pure_bind, callerLoc, deliver, hsp, hcod,
        Option.getD_some, Int.toNat_natCast, hpinE', List.cons_append, List.nil_append,
        StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, hpend]
  have hpat : (Sem.IntTy.mk 256 false).pattern (val : Int) = val := by
    simp only [Sem.IntTy.pattern]
    have h1 : (val : Int) % (2 ^ 256 : Nat) = ((val % 2 ^ 256 : Nat) : Int) := (Int.natCast_emod _ _).symm
    rw [h1, Int.toNat_natCast, Nat.mod_eq_of_lt hvalLt]
  have hsStore : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.walk (.host .storage locSlot none) entry0.entryTy [] (.store pl.ty (.int val))] } :: rest⟩ s' w
      ⟨{ fr with work := [.finish] } :: rest⟩ s' (stored I w locSlot val) := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, storeRef]
    rw [storeState]
    simp only [typeInfo, hti, htk, hpat, expectSome_some, pure_bind, stateWrite, specHost_sstore, Fe.EVM.sstore]
    simp [hperm, stored]
    rfl
  have hsFin : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.finish] } :: rest⟩ s' (stored I w locSlot val)
      ⟨fr.succ :: rest⟩ s' (stored I w locSlot val) := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      next_eq (fr := { fr with work := [.finish] }) hat.flags hat.block hat.stmt,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
    simp [Frame.succ]
  exact .step hs1 (.step hsWalk (.step hsPush (hStepsLoc.trans (.step hsDeliver (.step hsStore (.single hsFin))))))

private theorem wrap_mul_lt_ds {a b : Nat} (h : a * b < 2 ^ 256) :
    (((a : Int) * (b : Int)) % (2 ^ 256 : Int)).toNat = a * b := by omega

private theorem wrap_add_lt_ds {a b : Nat} (h : a + b < 2 ^ 256) :
    (((a : Int) + (b : Int)) % (2 ^ 256 : Int)).toNat = a + b := by omega

private theorem pb_beq_cap_ds {pb : PlaceBase} {k : ValueId} (h : (pb == .capabilityTarget k) = true) :
    pb = .capabilityTarget k := by
  cases pb with
  | capabilityTarget m =>
    have hm : m = k := beq_iff_eq.mp (by simpa [BEq.beq, instBEqPlaceBase.beq] using h)
    rw [hm]
  | _ => cases h

private theorem pb_beq_root_ds {pb : PlaceBase} {k : Nat} (h : (pb == .root k) = true) :
    pb = .root k := by
  cases pb with
  | root m =>
    have hm : m = k := beq_iff_eq.mp (by simpa [BEq.beq, instBEqPlaceBase.beq] using h)
    rw [hm]
  | _ => cases h

private theorem path_beq_f00_ds {l : List Step} (h : (l == [.field 0, .field 0]) = true) :
    l = [.field 0, .field 0] := by
  cases l with
  | nil => simp at h
  | cons s0 l1 =>
    cases l1 with
    | nil => simp at h
    | cons s1 l2 =>
      cases l2 with
      | cons _ _ => simp at h
      | nil =>
        cases s0 with
        | field k0 =>
          cases s1 with
          | field k1 =>
            have hk : k0 = 0 ∧ k1 = 0 := by
              simpa [List.beq, BEq.beq, instBEqStep.beq, Bool.and_eq_true, beq_iff_eq] using h
            rw [hk.1, hk.2]
          | _ => simp [List.beq, BEq.beq, instBEqStep.beq] at h
        | _ => simp [List.beq, BEq.beq, instBEqStep.beq] at h

private theorem path_beq_f0e_ds {l : List Step} {k : ValueId} (h : (l == [.field 0, .entry k]) = true) :
    l = [.field 0, .entry k] := by
  cases l with
  | nil => simp at h
  | cons s0 l1 =>
    cases l1 with
    | nil => simp at h
    | cons s1 l2 =>
      cases l2 with
      | cons _ _ => simp at h
      | nil =>
        cases s0 with
        | field k0 =>
          cases s1 with
          | entry k1 =>
            have hk : k0 = 0 ∧ k1 = k := by
              simpa [List.beq, BEq.beq, instBEqStep.beq, Bool.and_eq_true, beq_iff_eq] using h
            rw [hk.1, hk.2]
          | _ => simp [List.beq, BEq.beq, instBEqStep.beq] at h
        | _ => simp [List.beq, BEq.beq, instBEqStep.beq] at h

private theorem inputTarget_beq_val_ds {t : InputTarget} {k : ValueId} (h : (t == .value k) = true) :
    t = .value k := by
  cases t with
  | value n =>
    have hn : n = k := beq_iff_eq.mp (by simpa [BEq.beq, instBEqInputTarget.beq] using h)
    rw [hn]
  | root _ => cases h

private theorem enterDynStringStore {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gN : FuncId} {b : Body}
    {i0 i1 : Input} {rt0 rt1 rt2 : RootInfo} {vi0 vi1 : ValueInfo} {ti1 : TypeInfo} {ck1 : CapabilityKind} {innerTy : TypeId}
    {slot eAddr len encSize : Nat} {arg1 : Value} {effects : Array (Nat × Ref)}
    {s : InterpState} {w : World}
    (hbn : bodyOf P gN = some b)
    (hbPC : b.paramCount = 2) (hbNoFl : simpleNoFlags b = true) (hbVals2 : 2 ≤ b.values.size)
    (hinL : b.inputs.toList = [i0, i1]) (hrtL : b.roots.toList = [rt0, rt1, rt2])
    (hvi0 : b.values[0]? = some vi0) (hvi1 : b.values[1]? = some vi1)
    (hi0 : (match i0.input with | .param 0 _ false => true | _ => false) = true)
    (ht0 : i0.target = .value 0) (hty0 : P.types[vi0.ty]?.isSome = true)
    (hi1 : (match i1.input with | .param 1 _ false => true | _ => false) = true)
    (ht1 : i1.target = .value 1) (hti1 : P.types[vi1.ty]? = some ti1) (htk1 : ti1.kind = .capability ck1 innerTy)
    (hrt0Slot : isRootSlot rt0 = true) (hrt1Slot : isRootSlot rt1 = true) (hrt2Slot : isRootSlot rt2 = true)
    (harg1 : (∃ cStr path xStr, arg1 = .ref (.cell cStr path) ∧ s.cells[cStr]? = some (some xStr) ∧
        xStr.get path = .ok (.agg #[.ptr eAddr, .int len, .int encSize])) ∨
      arg1 = .agg #[.ptr eAddr, .int len, .int encSize]) :
    ∃ s1 cStr path xStr,
      let fr0 : Frame := ((frame0 gN b effects s.cells.size).setVal 0 (.ref (.host .storage slot none))).setVal 1 (.ref (.cell cStr path))
      EnterOk P (specHost regionLen creations) I gN #[.ref (.host .storage slot none), arg1] effects s w fr0 s1 w ∧
      s.cells.size + 3 ≤ s1.cells.size ∧
      s1.cells[cStr]? = some (some xStr) ∧
      xStr.get path = .ok (.agg #[.ptr eAddr, .int len, .int encSize]) ∧
      (∀ G w' st', StRel G s w' st' → StRel G s1 w' st') ∧
      (∀ G, (∀ e' ∈ G.objs, e'.cell < s.cells.size) → CellsKeep s.cells.size s s1 G G) := by
  have hnf : NoFlags b := simpleNoFlags_noFlags hbNoFl
  have hflE : (b.drops.map (·.flags)).getD #[] = #[] := simpleNoFlags_flags_empty hbNoFl
  have hinsArr : b.inputs = #[i0, i1] := by have := congrArg List.toArray hinL; simpa using this
  have hrootsArr : b.roots = #[rt0, rt1, rt2] := by have := congrArg List.toArray hrtL; simpa using this
  have hrt0K : (∃ k, rt0.kind = .localSlot k) ∨ (∃ k, rt0.kind = .paramPlace k) := by
    unfold isRootSlot at hrt0Slot; cases hk : rt0.kind <;> simp [hk] at hrt0Slot
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  have hrt1K : (∃ k, rt1.kind = .localSlot k) ∨ (∃ k, rt1.kind = .paramPlace k) := by
    unfold isRootSlot at hrt1Slot; cases hk : rt1.kind <;> simp [hk] at hrt1Slot
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  have hrt2K : (∃ k, rt2.kind = .localSlot k) ∨ (∃ k, rt2.kind = .paramPlace k) := by
    unfold isRootSlot at hrt2Slot; cases hk : rt2.kind <;> simp [hk] at hrt2Slot
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  obtain ⟨ti0, hti0⟩ := Option.isSome_iff_exists.mp hty0
  have hmat0 : (materialize P vi0.ty (.ref (.host .storage slot none)) : InterpM Env World Value) =
      pure (.ref (.host .storage slot none)) := by
    unfold materialize; simp only [typeInfo, hti0, expectSome_some, pure_bind]
    cases ti0.kind <;> rfl
  obtain ⟨fn, oFn, pFn, dFn, rFn, hfnEq, hfkEq⟩ := bodyOf_func_kind hbn
  have hi0k : ∃ sp0, i0.input = .param 0 sp0 false := by
    cases hk : i0.input with
    | effect _ => rw [hk] at hi0; cases hi0
    | param k sp sc =>
      rw [hk] at hi0
      cases k with
      | succ _ => cases hi0
      | zero => cases sc with | true => cases hi0 | false => exact ⟨sp, rfl⟩
  have hi1k : ∃ sp1, i1.input = .param 1 sp1 false := by
    cases hk : i1.input with
    | effect _ => rw [hk] at hi1; cases hi1
    | param k sp sc =>
      rw [hk] at hi1
      cases k with
      | zero => cases hi1
      | succ n => cases n with
        | succ _ => cases hi1
        | zero => cases sc with | true => cases hi1 | false => exact ⟨sp, rfl⟩
  obtain ⟨sp0, hi0Eq⟩ := hi0k
  obtain ⟨sp1, hi1Eq⟩ := hi1k
  let frPre := frame0 gN b effects s.cells.size
  let frMid := frPre.setVal 0 (.ref (.host .storage slot none))
  have hflS := applyFlags_eq (ρ := Env) (σ := World) (fr := frPre) hnf (.blockStart b.entry)
  have hrootsEq : (rootsFrom effects s.cells.size b.roots.toList).toArray =
      #[some (Ref.cell s.cells.size []), some (Ref.cell (s.cells.size + 1) []), some (Ref.cell (s.cells.size + 2) [])] := by
    rcases hrt0K with ⟨_, h0⟩ | ⟨_, h0⟩ <;> rcases hrt1K with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hrt2K with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      simp [rootsFrom, rootRefAt, allocRoot, hrtL, h0, h1, h2, Nat.add_assoc]
  have hfrPreEq : Frame.mk gN b b.entry 0 (Array.replicate b.values.size none)
      #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])]
      #[] none #[] [] ((b.drops.map (·.flags)).getD #[]) = frPre := by
    unfold frPre frame0; rw [hrootsEq, hflE]
  have hdef0 : (frPre.define 0 (.ref (.host .storage slot none)) : InterpM Env World Frame) = pure frMid :=
    define_eq (fr := frPre) (by show 0 < (Array.replicate b.values.size none).size; rw [Array.size_replicate]; omega)
  let sA : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rt0.ty }
  let sB : InterpState := { sA with cells := sA.cells.push none, tys := sA.tys.push rt1.ty }
  let sC : InterpState := { sB with cells := sB.cells.push none, tys := sB.tys.push rt2.ty }
  have hnc0 : ((newCell rt0.ty none : InterpM Env World Nat).run s).run = pure (.ok (s.cells.size, sA)) := rfl
  have hnc1 : ((newCell rt1.ty none : InterpM Env World Nat).run sA).run = pure (.ok (s.cells.size + 1, sB)) := by
    simp [newCell, sA, sB]
  have hnc2 : ((newCell rt2.ty none : InterpM Env World Nat).run sB).run = pure (.ok (s.cells.size + 2, sC)) := by
    simp [newCell, sA, sB, sC, Nat.add_assoc]
  have hbdPre : frPre.body = b := rfl
  have hbdMid : frMid.body = b := rfl
  have hsz2 : (#[Value.ref (.host .storage slot none), arg1] : Array Value).size = 2 := rfl
  have hrelSC : ∀ G w' st', StRel G s w' st' → StRel G sC w' st' := fun G w' st' h =>
    stRel_pushCell_fresh_ds (stRel_pushCell_fresh_ds (stRel_pushCell_fresh_ds h))
  have hckSC : ∀ G, (∀ e' ∈ G.objs, e'.cell < s.cells.size) → CellsKeep s.cells.size s sC G G := fun G hobj => by
    have h0 := CellsKeep.refl s.cells.size s G
    have h1 := cellsKeep_pushCell_none_ds (ty := rt0.ty) h0 (Nat.le_refl _) hobj
    have h2 := cellsKeep_pushCell_none_ds (ty := rt1.ty) h1 (by simp []) (fun e' he' => Nat.lt_trans (hobj e' he') (by simp []))
    exact cellsKeep_pushCell_none_ds (ty := rt2.ty) h2 (by simp [sA, sB]; omega) (fun e' he' => Nat.lt_trans (hobj e' he') (by simp [sA, sB]))
  have hmatStep : ∃ s1 cStr path xStr,
      (((materialize P vi1.ty arg1 : InterpM Env World Value).run sC).run) =
        pure (.ok (.ref (.cell cStr path), s1)) ∧
      s.cells.size + 3 ≤ s1.cells.size ∧
      s1.cells[cStr]? = some (some xStr) ∧
      xStr.get path = .ok (.agg #[.ptr eAddr, .int len, .int encSize]) ∧
      (∀ G w' st', StRel G s w' st' → StRel G s1 w' st') ∧
      (∀ G, (∀ e' ∈ G.objs, e'.cell < s.cells.size) → CellsKeep s.cells.size s s1 G G) := by
    rcases harg1 with ⟨cStr, path, xStr, rfl, hcStr, hgetPath⟩ | rfl
    · have hcStrLt : cStr < s.cells.size := (Array.getElem?_eq_some_iff.mp hcStr).1
      refine ⟨sC, cStr, path, xStr, ?_, by simp [sC, sB, sA], ?_, hgetPath, hrelSC, hckSC⟩
      · unfold materialize typeInfo; rw [hti1]; simp only [expectSome_some, pure_bind, htk1]; rfl
      · dsimp only [sC, sB, sA]
        rw [Array.getElem?_push_lt (by simp; omega), Array.getElem_push_lt (by simp; omega),
          Array.getElem_push_lt hcStrLt, ← Array.getElem?_eq_getElem hcStrLt]
        exact hcStr
    · let s1 : InterpState := { sC with cells := sC.cells.push (some (.agg #[.ptr eAddr, .int len, .int encSize])), tys := sC.tys.push innerTy }
      refine ⟨s1, sC.cells.size, [], .agg #[.ptr eAddr, .int len, .int encSize], ?_, by simp [s1, sC, sB, sA],
        by dsimp only [s1]; exact Array.getElem?_push_size, rfl,
        fun G w' st' h => stRel_pushCell_fresh_ds (hrelSC G w' st' h),
        fun G hobj => cellsKeep_pushCell_some_ds (hckSC G hobj) (by simp [sC, sB, sA]; omega)
          (fun e' he' => Nat.lt_trans (hobj e' he') (by simp [sC, sB, sA]; omega))⟩
      unfold materialize typeInfo
      rw [hti1]; simp only [expectSome_some, pure_bind, htk1, newCell, StateT.run_bind, ExceptT.run_bind]
      rfl
  obtain ⟨s1, cStr, path, xStr, hmat1, hs1Ge, hcStr1, hget1, hrelS1, hckS1⟩ := hmatStep
  have hdef1 : (frMid.define 1 (.ref (.cell cStr path)) : InterpM Env World Frame) =
      pure (frMid.setVal 1 (.ref (.cell cStr path))) :=
    define_eq (fr := frMid) (by show 1 < ((Array.replicate b.values.size none).set! 0 _).size; rw [Array.size_set!, Array.size_replicate]; omega)
  refine ⟨s1, cStr, path, xStr, ?_, hs1Ge, hcStr1, hget1, hrelS1, hckS1⟩
  have hmapRoots :
      ∀ (f : RootInfo → InterpM Env World (Option Ref)),
        (∀ rt, isRootSlot rt = true → f rt = some <$> (Ref.cell · []) <$> newCell rt.ty none) →
        (((b.roots.mapM f).run s).run) =
          pure (Except.ok (#[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])], sC)) := by
    intro f hf
    rw [Array.mapM_eq_mapM_toList, hrtL]
    simp only [List.mapM_cons, List.mapM_nil, hf rt0 hrt0Slot, hf rt1 hrt1Slot, hf rt2 hrt2Slot,
      StateT.run_bind, ExceptT.run_bind, 
      StateT.run_map, ExceptT.run_map, hnc0, hnc1, hnc2,
      StateT.run_pure, ExceptT.run_pure, Except.map, map_pure, pure_bind]
  unfold EnterOk enter
  simp only [hfnEq, hfkEq, hbPC, hsz2, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, expectSome_some, pure_bind]
  have harg0Get : (#[Value.ref (.host .storage slot none), arg1] : Array Value)[0]? =
      some (.ref (.host .storage slot none)) := rfl
  have harg1Get : (#[Value.ref (.host .storage slot none), arg1] : Array Value)[1]? = some arg1 := rfl
  simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
  rw [hmapRoots _ (fun rt hrt => by unfold isRootSlot at hrt; cases hk : rt.kind <;> simp [hk] at hrt ⊢)]
  simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
    StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
    StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map,
    hfrPreEq, hflS, hinsArr, ← Array.foldlM_toList,
    List.foldlM_cons, List.foldlM_nil, hi0Eq, ht0, hi1Eq, ht1,
    Frame.valueTy, hbdPre, hvi0, harg0Get, harg1Get,
    expectSome_some, pure_bind]
  rcases harg1 with ⟨cA, pA, _, rfl, _, _⟩ | rfl <;>
  · dsimp only
    simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      Fe.M.exec_map,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map,
      hbdMid, hvi1, expectSome_some,
      hmat0, hmat1, hdef0, hdef1, pure_bind]
    rfl

/-! ## Section 2: Tail-Zeroing Loop (`bClearLoop` / `bClearBody` / `bClearDone` ↔ `nb10` / `nb11` / `nb12`) -/

private theorem dynStringStore_clearLoop {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {b : Body} {entry0 : EntryLocate} {payTy : TypeId}
    {slot oldWords _startClear : Nat} {vSlot vOldWords vStartClear vIdxC vNextCPhi vLocC vSlotIC vC : Nat}
    {locU : String} {locTy : Fe.Sonatina.Ty} {bidTailJoin bidClearLoop bidClearBody bidClearDone : Nat}
    {bClearLoop bClearBody bClearDone : HBlock}
    {nb10 nb11 nb12 : Block}
    {vOldW : ValueId}
    {sid10_0 sid10_1 sid10_2 : Nat} {vI10 vIF10 vLt10 : ValueId}
    {plR2_10 : Fe.IR.Place} {md10 : ReadMode} {fI10 l10 r10 cnd10 : Fe.IR.Operand}
    {t11 t12 : Fe.IR.Successor}
    {sid11_0 sid11_1 sid11_2 sid11_3 sid11_4 sid11_5 sid11_6 sid11_7 sid11_8 sid11_9 : Nat}
    {v0_11 vKey11 vU0_11 v1_11 vI1_11 vNxt11 vNxtF11 vU1_11 : ValueId}
    {c0_11 cu0_11 c1_11 cu1_11 : SConst}
    {plR2a_11 plEnt11 plR2b_11 plR2c_11 : Fe.IR.Place} {md11a md11b : ReadMode}
    {sv0_11 l11 r11 fNxt11 svNxt11 : Fe.IR.Operand} {t10_11 : Fe.IR.Successor}
    {sid12_0 : Nat} {vU0_12 : ValueId} {cu0_12 : SConst}
    {rt2 : RootInfo} {cR2 n0 : Nat} {G : W} {s0 : InterpState} {rest : List Frame}
    (info : SolStringStorageInfo P b 0 payTy)
    (hperm : I.perm = true) (hslot : slot < 2 ^ 256) (hOW : oldWords < 2 ^ 256)
    (hroots2 : b.roots[2]? = some rt2) (hrt2Slot : isRootSlot rt2 = true)
    (hent : b.entries.find? (·.collection == payTy) = some entry0)
    (hspE : entry0.space = some .storage) (hcod : entry0.codec = none)
    (hpinE : P.types[entry0.entryTy]?.map (·.pinned) = some none)
    (hn0CR2 : n0 ≤ cR2) (hobjN0 : ∀ e ∈ G.objs, e.cell < n0)
    (hnf : NoFlags b)
    -- U blocks
    (hbCL : f.block? bidClearLoop = some bClearLoop)
    (hbCLP : bClearLoop.phis = [⟨vIdxC, .int 256, [(.var vStartClear, bidTailJoin), (.var vNextCPhi, bidClearBody)]⟩])
    (hbCLB : bClearLoop.body = [⟨[(vC, .int 1)], .base (.cmp .lt (.var vIdxC) (.var vOldWords))⟩])
    (hbCLT : bClearLoop.term = .base (.br (.var vC) bidClearBody bidClearDone))
    (hbidNe : bidTailJoin ≠ bidClearBody)
    (hndCL : [vSlot, vOldWords, vStartClear, vIdxC, vC].Nodup)
    (hbCB : f.block? bidClearBody = some bClearBody) (hbCBP : bClearBody.phis = [])
    (hbCBB : bClearBody.body =
      [⟨[(vLocC, locTy)],
         .base (.call locU [.var vSlot, .var vSlot, .var vIdxC])⟩,
       ⟨[(vSlotIC, .int 256)], .extractConst (.var vLocC) 0⟩,
       ⟨[], .base (.evm .sstore [.var vSlotIC, .imm 256 0])⟩,
       ⟨[(vNextCPhi, .int 256)], .base (.bin .add (.var vIdxC) (.imm 256 1))⟩])
    (hbCBT : bClearBody.term = .base (.jump bidClearLoop))
    (hndCB : [vSlot, vOldWords, vIdxC, vLocC, vSlotIC, vNextCPhi].Nodup)
    (hbCD : f.block? bidClearDone = some bClearDone)
    (hbCDP : bClearDone.phis = []) (hbCDB : bClearDone.body = []) (hbCDT : bClearDone.term = .base (.ret []))
    -- N blocks
    (hnb10 : b.blocks[10]? = some nb10) (hnb11 : b.blocks[11]? = some nb11) (hnb12 : b.blocks[12]? = some nb12)
    (hp10 : nb10.params = #[]) (hp11 : nb11.params = #[]) (hp12 : nb12.params = #[])
    (hss10 : nb10.statements.toList =
      [⟨sid10_0, .define vI10 (.load plR2_10 md10)⟩,
       ⟨sid10_1, .define vIF10 (.forward fI10)⟩,
       ⟨sid10_2, .define vLt10 (.binary (.comp .lt) l10 r10)⟩])
    (htm10 : nb10.terminator = .branch cnd10 t11 t12)
    (hvI10Lt : vI10 < b.values.size) (hvIF10Lt : vIF10 < b.values.size) (hvLt10Lt : vLt10 < b.values.size)
    (hnd10 : [0, vOldW, vI10, vIF10, vLt10].Nodup)
    (htuIF10 : isU256Val P b vIF10 = true)
    (hplR2_10 : plR2_10.base = .root 2 ∧ plR2_10.path = #[])
    (hfI10V : fI10.value = vI10) (hl10V : l10.value = vIF10) (hr10V : r10.value = vOldW)
    (hcnd10V : cnd10.value = vLt10)
    (ht11B : t11.block = 11) (ht11A : t11.args = #[]) (ht12B : t12.block = 12) (ht12A : t12.args = #[])
    (hss11 : nb11.statements.toList =
      [⟨sid11_0, .define v0_11 (.const c0_11)⟩,
       ⟨sid11_1, .define vKey11 (.load plR2a_11 md11a)⟩,
       ⟨sid11_2, .store plEnt11 sv0_11⟩,
       ⟨sid11_3, .define vU0_11 (.const cu0_11)⟩,
       ⟨sid11_4, .define v1_11 (.const c1_11)⟩,
       ⟨sid11_5, .define vI1_11 (.load plR2b_11 md11b)⟩,
       ⟨sid11_6, .define vNxt11 (.binary (.add .wrapping) l11 r11)⟩,
       ⟨sid11_7, .define vNxtF11 (.forward fNxt11)⟩,
       ⟨sid11_8, .store plR2c_11 svNxt11⟩,
       ⟨sid11_9, .define vU1_11 (.const cu1_11)⟩])
    (htm11 : nb11.terminator = .goto t10_11)
    (hv011Lt : v0_11 < b.values.size) (hvKey11Lt : vKey11 < b.values.size) (hvU011Lt : vU0_11 < b.values.size)
    (hv111Lt : v1_11 < b.values.size) (hvI111Lt : vI1_11 < b.values.size) (hvNxt11Lt : vNxt11 < b.values.size)
    (hvNxtF11Lt : vNxtF11 < b.values.size) (hvU111Lt : vU1_11 < b.values.size)
    (hnd11 : [0, vOldW, v0_11, vKey11, vU0_11, v1_11, vI1_11, vNxt11, vNxtF11, vU1_11].Nodup)
    (htuI111 : isU256Val P b vI1_11 = true)
    (hc0_11 : sconstInt? P c0_11 = some 0)
    (hplR2a_11 : plR2a_11.base = .root 2 ∧ plR2a_11.path = #[])
    (hplEnt11B : plEnt11.base = .capabilityTarget 0) (hplEnt11P : plEnt11.path.toList = [.field 0, .entry vKey11])
    (hplEnt11Ty : isIntTy P plEnt11.ty 256 false = true) (hsv0_11V : sv0_11.value = v0_11)
    (hcu0_11 : sconstUnitIs cu0_11 = true) (hc1_11 : sconstInt? P c1_11 = some 1)
    (hplR2b_11 : plR2b_11.base = .root 2 ∧ plR2b_11.path = #[])
    (hl11V : l11.value = vI1_11) (hr11V : r11.value = v1_11) (hfNxt11V : fNxt11.value = vNxt11)
    (hplR2c_11 : plR2c_11.base = .root 2 ∧ plR2c_11.path = #[]) (hsvNxt11V : svNxt11.value = vNxtF11)
    (hcu1_11 : sconstUnitIs cu1_11 = true) (ht10_11B : t10_11.block = 10) (ht10_11A : t10_11.args = #[])
    (hss12 : nb12.statements.toList = [⟨sid12_0, .define vU0_12 (.const cu0_12)⟩])
    (htm12 : nb12.terminator = .return none)
    (hvU012Lt : vU0_12 < b.values.size) (hcu0_12 : sconstUnitIs cu0_12 = true)
    -- Callee
    (hlocOk : payloadLocateOk P S.module locU entry0.locate = true) :
    ∀ (rem i : Nat) (s : InterpState) (w : World) (st : Fe.Sonatina.H.State) (o : FOut)
      (env : HEnv) (prev : Nat) (fr : Frame),
      oldWords - i ≤ rem →
      ((prev = bidTailJoin ∧ evalOp env (.var vStartClear) = some (.int 256 i)) ∨
       (prev = bidClearBody ∧ evalOp env (.var vNextCPhi) = some (.int 256 i))) →
      evalOp env (.var vSlot) = some (.int 256 slot) →
      evalOp env (.var vOldWords) = some (.int 256 oldWords) →
      StRel G s w st →
      CellsKeep n0 s0 s G G →
      cR2 < s.cells.size →
      s.cells[cR2]? = some (some (.int i)) →
      fr.body = b → fr.block = 10 → fr.stmt = 0 → fr.work = [] → fr.pending = none →
      fr.env.size = b.values.size → fr.sessions = #[] → fr.borrows = #[] →
      fr.roots[2]? = some (some (.cell cR2 [])) →
      fr.env[0]? = some (some (.ref (.host .storage slot none))) →
      fr.env[vOldW]? = some (some (.int oldWords)) →
      ExecBlocks S I f env (some prev) bidClearLoop st o →
      ∃ s' w' st' frRet,
        o = .ret [] st' ∧
        StRel G s' w' st' ∧
        CellsKeep n0 s0 s' G G ∧
        Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨frRet :: rest⟩ s' w' ∧
        AtReturn frRet unitValue := by
  intro rem
  induction rem with
  | zero =>
    intro i s w st o env prev fr hrem hprev hEvSlot hEvOW hrel hck hcR2Lt hcR2
      hfrB hfrBlk hfrSt hfrW hfrPend hfrSz hfrSess hfrBor hfrR2 hfr0 hfrOW hblks
    have hiGe : ¬(i < oldWords) := by omega
    obtain ⟨boCL, hbmCL, hresCL⟩ := hblocks_step_phi1_2 (val := .int 256 i) (hrun := hblks) hbCL hbCLP (by
      rcases hprev with ⟨rfl, hsc⟩ | ⟨rfl, hnx⟩
      · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, hsc]
      · simp only [beq_eq_false_iff_ne.mpr hbidNe.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          Option.bind_some, hnx])
    rw [hbCLB] at hbmCL
    let envCL0 : HEnv := env.insert vIdxC (.int 256 i)
    obtain ⟨envCL1, hbvCL1, hbmCL2⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st) hbmCL (by
      show stepInst S.ctx I envCL0 st _ = _
      simp only [stepInst, evalOp, envCL0, Std.TreeMap.getElem?_insert_self,
        env_get_ne (nodup_ne_ds hndCL (i := 3) (j := 1) rfl rfl (by decide)),
        show env[vOldWords]? = some (.int 256 oldWords) from hEvOW,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
        Fe.Sonatina.CmpOp.eval, beq_self_eq_true, hiGe, decide_false, Bool.false_eq_true, ↓reduceIte])
    have henvCL1 := bindVals_one_eq hbvCL1; subst henvCL1
    have hboCL := hbody_nil_eq hbmCL2; subst hboCL; dsimp only at hresCL
    have hblksCD := hblocks_br_next_ds (cond := false) hbCLT
      (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hresCL
    simp only [Bool.false_eq_true, ↓reduceIte] at hblksCD
    obtain ⟨boCD, hbmCD, hresCD⟩ := hblocks_step_body hbCD hbCDP hblksCD
    rw [hbCDB] at hbmCD; have hboCD := hbody_nil_eq hbmCD; subst hboCD; dsimp only at hresCD
    have hoRet : o = .ret [] st := hblocks_ret_vals_ds hbCDT rfl hresCD
    -- N: nb10 (lt false) -> nb12 -> return none
    have hSt10 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid10_0, .define vI10 (.load plR2_10 md10)⟩,
          ⟨sid10_1, .define vIF10 (.forward fI10)⟩,
          ⟨sid10_2, .define vLt10 (.binary (.comp .lt) l10 r10)⟩][k]? = some st_k) →
        nb10.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss10]; exact hk
    have hSt10End : nb10.statements[3]? = none := by rw [← Array.getElem?_toList, hss10]; rfl
    have hplR2_10Eq : plR2_10 = ⟨.root 2, #[], plR2_10.ty⟩ := by
      cases plR2_10; simp at hplR2_10; simp [hplR2_10.1, hplR2_10.2]
    have hN10_0 : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
        ⟨(fr.setVal vI10 (.int i)).succ :: rest⟩ s w :=
      steps_load_rootK_ds
        ⟨hfrB ▸ hnf, by rw [hfrB, hfrBlk]; exact hnb10, by rw [hfrSt, ← hplR2_10Eq]; exact hSt10 0 _ rfl, hfrW⟩
        (hfrB ▸ hroots2) hfrR2 hcR2 (by rw [hfrSz]; exact hvI10Lt)
    let fr10_1 := (fr.setVal vI10 (.int i)).succ
    have hN10_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr10_1) (rest := rest) (s := s) (w := w)
      ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb10,
       by show nb10.statements[fr.stmt + 1]? = _; rw [hfrSt]; exact hSt10 1 _ rfl, rfl⟩
      (by rw [hfI10V]; exact succ_setVal_env_self (fr := fr) (by rw [hfrSz]; exact hvI10Lt))
      (by rw [succ_setVal_env_size, hfrSz]; exact hvIF10Lt)
    let fr10_2 := (fr10_1.setVal vIF10 (.int i)).succ
    have hN10_2 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr10_2) (rest := rest) (s := s) (w := w)
      ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb10,
       by show nb10.statements[fr.stmt + 1 + 1]? = _; rw [hfrSt]; exact hSt10 2 _ rfl, rfl⟩
      (by rw [hl10V]; exact succ_setVal_env_self (fr := fr10_1) (by rw [succ_setVal_env_size, hfrSz]; exact hvIF10Lt))
      (by rw [hr10V, succ_setVal_env_ne (nodup_ne_ds hnd10 (i := 1) (j := 3) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne_ds hnd10 (i := 1) (j := 2) rfl rfl (by decide))]; exact hfrOW)
      (by show isU256Val P fr.body l10.value = true; rw [hfrB, hl10V]; exact htuIF10)
      (by rw [succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvLt10Lt)
    have hcmpF : Fe.Sem.IntTy.compare .lt (i : Int) (oldWords : Int) = false := by
      simp [Fe.Sem.IntTy.compare]; omega
    rw [hcmpF] at hN10_2
    let fr10_3 := (fr10_2.setVal vLt10 (.bool false)).succ
    have hBr12 : StepTo P (specHost regionLen creations) I ⟨fr10_3 :: rest⟩ s w
        ⟨{ fr10_3 with block := 12, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr10_3) (blk := nb10) (tgtBlk := nb12) (cnd := cnd10) (tT := t11) (tF := t12) (cond := false)
        (rest := rest) (s := s) (w := w)
        (hfrB ▸ hnf) (by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb10)
        (by show nb10.statements[fr.stmt + 1 + 1 + 1]? = none; rw [hfrSt]; exact hSt10End) rfl htm10
        (by rw [hcnd10V]; exact succ_setVal_env_self (fr := fr10_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvLt10Lt))
        (by show fr.body.blocks[t12.block]? = some nb12; rw [hfrB, ht12B]; exact hnb12) hp12 ht12A
      simpa [ht12B] using h
    let fr12_0 : Frame := { fr10_3 with block := 12, stmt := 0, work := [] }
    have h12_0Sz : fr12_0.env.size = b.values.size := by
      simp only [fr12_0, fr10_3, fr10_2, fr10_1, succ_setVal_env_size, hfrSz]
    have hN12_0 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr12_0) (rest := rest) (s := s) (w := w)
      ⟨hfrB ▸ hnf, by show fr.body.blocks[12]? = _; rw [hfrB]; exact hnb12, by rw [← Array.getElem?_toList, hss12]; rfl, rfl⟩
      hcu0_12 (by rw [h12_0Sz]; exact hvU012Lt)
    let frRet := (fr12_0.setVal vU0_12 unitValue).succ
    refine ⟨s, w, st, frRet, hoRet, hrel, hck,
      hN10_0.trans (.step hN10_1 (.step hN10_2 (.step hBr12 (.single hN12_0)))),
      ⟨rfl, by simp only [frRet, fr12_0, fr10_3, fr10_2, fr10_1, Frame.setVal, Frame.succ, hfrSess],
       by simp only [frRet, fr12_0, fr10_3, fr10_2, fr10_1, Frame.setVal, Frame.succ, hfrBor],
       fun _ => by rw [applyFlags_eq (by simp only [frRet, fr12_0, fr10_3, fr10_2, fr10_1, Frame.setVal, Frame.succ, hfrB]; exact hnf)]; rfl,
       nb12, none, by simp only [frRet, fr12_0, fr10_3, fr10_2, fr10_1, Frame.setVal, Frame.succ, hfrB, hnb12],
       by simp only [frRet, fr12_0, Frame.setVal, Frame.succ]; rw [← Array.getElem?_toList, hss12]; rfl,
       htm12, rfl⟩⟩
  | succ rem' ih =>
    intro i s w st o env prev fr hrem hprev hEvSlot hEvOW hrel hck hcR2Lt hcR2
      hfrB hfrBlk hfrSt hfrW hfrPend hfrSz hfrSess hfrBor hfrR2 hfr0 hfrOW hblks
    by_cases hiLt : i < oldWords
    · -- Body iteration: i < oldWords
      have hi256 : i < 2 ^ 256 := by omega
      have hiNxt256 : i + 1 < 2 ^ 256 := by omega
      obtain ⟨boCL, hbmCL, hresCL⟩ := hblocks_step_phi1_2 (val := .int 256 i) (hrun := hblks) hbCL hbCLP (by
        rcases hprev with ⟨rfl, hsc⟩ | ⟨rfl, hnx⟩
        · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, hsc]
        · simp only [beq_eq_false_iff_ne.mpr hbidNe.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            Option.bind_some, hnx])
      rw [hbCLB] at hbmCL
      let envCL0 : HEnv := env.insert vIdxC (.int 256 i)
      obtain ⟨envCL1, hbvCL1, hbmCL2⟩ := hbody_step_ok_ds (vals := [.int 1 1]) (st1 := st) hbmCL (by
        show stepInst S.ctx I envCL0 st _ = _
        simp only [stepInst, evalOp, envCL0, Std.TreeMap.getElem?_insert_self,
          env_get_ne (nodup_ne_ds hndCL (i := 3) (j := 1) rfl rfl (by decide)),
          show env[vOldWords]? = some (.int 256 oldWords) from hEvOW,
          Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
          Fe.Sonatina.CmpOp.eval, beq_self_eq_true, hiLt, decide_true, ↓reduceIte])
      have henvCL1 := bindVals_one_eq hbvCL1; subst henvCL1
      have hboCL := hbody_nil_eq hbmCL2; subst hboCL; dsimp only at hresCL
      have hblksCB := hblocks_br_next_ds (cond := true) hbCLT
        (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, ↓reduceIte]) hresCL
      simp only [↓reduceIte] at hblksCB
      obtain ⟨boCB, hbmCB, hresCB⟩ := hblocks_step_body hbCB hbCBP hblksCB
      rw [hbCBB] at hbmCB
      let envB0 : HEnv := envCL0.insert vC (.int 1 1)
      have hB0_slot : envB0[vSlot]? = some (.int 256 slot) := by
        simp only [envB0, envCL0, env_get_ne (nodup_ne_ds hndCL (i := 4) (j := 0) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndCL (i := 3) (j := 0) rfl rfl (by decide))]; exact hEvSlot
      have hB0_ow : envB0[vOldWords]? = some (.int 256 oldWords) := by
        simp only [envB0, envCL0, env_get_ne (nodup_ne_ds hndCL (i := 4) (j := 1) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndCL (i := 3) (j := 1) rfl rfl (by decide))]; exact hEvOW
      have hB0_i : envB0[vIdxC]? = some (.int 256 i) := by
        simp only [envB0, envCL0, env_get_ne (nodup_ne_ds hndCL (i := 4) (j := 3) rfl rfl (by decide)),
          Std.TreeMap.getElem?_insert_self]
      -- bClearBody[0]: loc = Payload::locate(slot, slot, i)
      obtain ⟨oLoc, hcLoc, hbmCB1⟩ := hbody_call_out_ds (vs := [.int 256 slot, .int 256 slot, .int 256 i]) hbmCB (by
        show [Fe.Sonatina.Operand.var vSlot, Fe.Sonatina.Operand.var vSlot, Fe.Sonatina.Operand.var vIdxC].mapM (evalOp envB0) = _
        simp only [List.mapM_cons, List.mapM_nil, evalOp, hB0_slot, hB0_i, pure_bind]; rfl)
      let dataSlot := fromByteArrayBigEndian (KEC (Fe.Sem.natBytes slot 32)) % 2 ^ 256
      let locSlot := (dataSlot + i) % 2 ^ 256
      have hlocSlotLt : locSlot < 2 ^ 256 := Nat.mod_lt _ (by decide)
      obtain ⟨hoLoc, _, _, _⟩ :=
        payloadLocate_sound (G := {}) (regionLen := regionLen) (creations := creations) (I := I) (s := s) (w := w) (rest := [])
          hlocOk hslot hi256 hcLoc
      subst hoLoc
      obtain ⟨envB1, hbvB1, hbmCB2⟩ := hbmCB1
      have henvB1 := bindVals_one_eq hbvB1; subst henvB1
      -- bClearBody[1]: slotI = extractConst loc 0
      obtain ⟨envB2, hbvB2, hbmCB3⟩ := hbody_step_ok_ds (vals := [.int 256 locSlot]) (st1 := st) hbmCB2 (by
        simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, List.getElem?_cons_zero]; rfl)
      have henvB2 := bindVals_one_eq hbvB2; subst henvB2
      -- bClearBody[2]: evm_sstore slotI 0 (I.perm = true!)
      let st1 : Fe.Sonatina.H.State :=
        { st with world := { st.world with accounts := storeWord I.codeOwner st.world.accounts (UInt256.ofNat locSlot) (UInt256.ofNat 0) } }
      obtain ⟨envB3, hbvB3, hbmCB4⟩ := hbody_step_ok_ds (vals := []) (st1 := st1) hbmCB3 (by
        have hss := stepInst_sstore_ops (c := S.ctx) (I := I) (st := st)
          (env := (envB0.insert vLocC (.agg [.int 256 locSlot, .int 256 0])).insert vSlotIC (.int 256 locSlot))
          (o0 := .var vSlotIC) (o1 := .imm 256 0) (a := locSlot) (y := 0)
          (by simp only [evalOp, Std.TreeMap.getElem?_insert_self])
          (by simp only [evalOp])
        rw [hperm] at hss; simpa only [↓reduceIte] using hss)
      have henvB3 : envB3 = (envB0.insert vLocC (.agg [.int 256 locSlot, .int 256 0])).insert vSlotIC (.int 256 locSlot) := by
        simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil,
          Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at hbvB3
        exact hbvB3.symm
      subst henvB3
      -- bClearBody[3]: next = i + 1
      have hadd1 := wrap_add_lt_ds hiNxt256
      obtain ⟨envB4, hbvB4, hbmCB5⟩ := hbody_step_ok_ds (vals := [.int 256 (i + 1)]) (st1 := st1) hbmCB4 (by
        simp only [stepInst, evalOp,
          env_get_ne (nodup_ne_ds hndCB (i := 4) (j := 2) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndCB (i := 3) (j := 2) rfl rfl (by decide)),
          hB0_i, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
          Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hadd1, ↓reduceIte]; rfl)
      have henvB4 := bindVals_one_eq hbvB4; subst henvB4
      have hboCB := hbody_nil_eq hbmCB5; subst hboCB; dsimp only at hresCB
      have hblksNext := hblocks_jump_next_ds hbCBT hresCB
      -- N side: nb10 (lt true) -> nb11 -> nb10
      have hSt10 : ∀ (k : Nat) (st_k : Statement),
          ([⟨sid10_0, .define vI10 (.load plR2_10 md10)⟩,
            ⟨sid10_1, .define vIF10 (.forward fI10)⟩,
            ⟨sid10_2, .define vLt10 (.binary (.comp .lt) l10 r10)⟩][k]? = some st_k) →
          nb10.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss10]; exact hk
      have hSt10End : nb10.statements[3]? = none := by rw [← Array.getElem?_toList, hss10]; rfl
      have hplR2_10Eq : plR2_10 = ⟨.root 2, #[], plR2_10.ty⟩ := by
        cases plR2_10; simp at hplR2_10; simp [hplR2_10.1, hplR2_10.2]
      have hN10_0 : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
          ⟨(fr.setVal vI10 (.int i)).succ :: rest⟩ s w :=
        steps_load_rootK_ds
          ⟨hfrB ▸ hnf, by rw [hfrB, hfrBlk]; exact hnb10, by rw [hfrSt, ← hplR2_10Eq]; exact hSt10 0 _ rfl, hfrW⟩
          (hfrB ▸ hroots2) hfrR2 hcR2 (by rw [hfrSz]; exact hvI10Lt)
      let fr10_1 := (fr.setVal vI10 (.int i)).succ
      have hN10_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr10_1) (rest := rest) (s := s) (w := w)
        ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb10,
         by show nb10.statements[fr.stmt + 1]? = _; rw [hfrSt]; exact hSt10 1 _ rfl, rfl⟩
        (by rw [hfI10V]; exact succ_setVal_env_self (fr := fr) (by rw [hfrSz]; exact hvI10Lt))
        (by rw [succ_setVal_env_size, hfrSz]; exact hvIF10Lt)
      let fr10_2 := (fr10_1.setVal vIF10 (.int i)).succ
      have hN10_2 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr10_2) (rest := rest) (s := s) (w := w)
        ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb10,
         by show nb10.statements[fr.stmt + 1 + 1]? = _; rw [hfrSt]; exact hSt10 2 _ rfl, rfl⟩
        (by rw [hl10V]; exact succ_setVal_env_self (fr := fr10_1) (by rw [succ_setVal_env_size, hfrSz]; exact hvIF10Lt))
        (by rw [hr10V, succ_setVal_env_ne (nodup_ne_ds hnd10 (i := 1) (j := 3) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne_ds hnd10 (i := 1) (j := 2) rfl rfl (by decide))]; exact hfrOW)
        (by show isU256Val P fr.body l10.value = true; rw [hfrB, hl10V]; exact htuIF10)
        (by rw [succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvLt10Lt)
      have hcmpT : Fe.Sem.IntTy.compare .lt (i : Int) (oldWords : Int) = true := by
        simp [Fe.Sem.IntTy.compare]; omega
      rw [hcmpT] at hN10_2
      let fr10_3 := (fr10_2.setVal vLt10 (.bool true)).succ
      have hBr11 : StepTo P (specHost regionLen creations) I ⟨fr10_3 :: rest⟩ s w
          ⟨{ fr10_3 with block := 11, stmt := 0, work := [] } :: rest⟩ s w := by
        have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
          (fr := fr10_3) (blk := nb10) (tgtBlk := nb11) (cnd := cnd10) (tT := t11) (tF := t12) (cond := true)
          (rest := rest) (s := s) (w := w)
          (hfrB ▸ hnf) (by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb10)
          (by show nb10.statements[fr.stmt + 1 + 1 + 1]? = none; rw [hfrSt]; exact hSt10End) rfl htm10
          (by rw [hcnd10V]; exact succ_setVal_env_self (fr := fr10_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvLt10Lt))
          (by show fr.body.blocks[t11.block]? = some nb11; rw [hfrB, ht11B]; exact hnb11) hp11 ht11A
        simpa [ht11B] using h
      let fr11_0_raw : Frame := { fr10_3 with block := 11, stmt := 0, work := [] }
      obtain ⟨fr11_0, hfr11_0Eq, h11F, h11B, h11Blk, h11St, h11W, h11Pend, h11Rts, h11Sz, h11Env, h11Sess, h11Bor, _⟩ :=
        frame_seal_ds (fr := fr11_0_raw) (f := fr.func) (b := b) (blk := 11) (st := 0) (rs := fr11_0_raw.roots) (n := b.values.size)
          rfl hfrB rfl rfl rfl hfrPend rfl (by simp only [fr11_0_raw, fr10_3, fr10_2, fr10_1, succ_setVal_env_size, hfrSz])
      have h11_r2 : fr11_0.roots[2]? = some (some (.cell cR2 [])) := by
        rw [h11Rts]; show fr10_3.roots[2]? = _
        exact succ_setVal_rootK_ds (hfrB ▸ hroots2) hrt2Slot
          (succ_setVal_rootK_ds (hfrB ▸ hroots2) hrt2Slot
            (succ_setVal_rootK_ds (hfrB ▸ hroots2) hrt2Slot hfrR2))
      have h11_0 : fr11_0.env[0]? = some (some (.ref (.host .storage slot none))) := by
        rw [h11Env, succ_setVal_env_ne (nodup_ne_ds hnd10 (i := 0) (j := 4) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd10 (i := 0) (j := 3) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd10 (i := 0) (j := 2) rfl rfl (by decide))]; exact hfr0
      have h11_ow : fr11_0.env[vOldW]? = some (some (.int oldWords)) := by
        rw [h11Env, succ_setVal_env_ne (nodup_ne_ds hnd10 (i := 1) (j := 4) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd10 (i := 1) (j := 3) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd10 (i := 1) (j := 2) rfl rfl (by decide))]; exact hfrOW
      have hSt11 : ∀ (k : Nat) (st_k : Statement),
          ([⟨sid11_0, .define v0_11 (.const c0_11)⟩,
            ⟨sid11_1, .define vKey11 (.load plR2a_11 md11a)⟩,
            ⟨sid11_2, .store plEnt11 sv0_11⟩,
            ⟨sid11_3, .define vU0_11 (.const cu0_11)⟩,
            ⟨sid11_4, .define v1_11 (.const c1_11)⟩,
            ⟨sid11_5, .define vI1_11 (.load plR2b_11 md11b)⟩,
            ⟨sid11_6, .define vNxt11 (.binary (.add .wrapping) l11 r11)⟩,
            ⟨sid11_7, .define vNxtF11 (.forward fNxt11)⟩,
            ⟨sid11_8, .store plR2c_11 svNxt11⟩,
            ⟨sid11_9, .define vU1_11 (.const cu1_11)⟩][k]? = some st_k) →
          nb11.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss11]; exact hk
      have hSt11End : nb11.statements[10]? = none := by rw [← Array.getElem?_toList, hss11]; rfl
      have hplR2aEq : plR2a_11 = ⟨.root 2, #[], plR2a_11.ty⟩ := by cases plR2a_11; simp at hplR2a_11; simp [hplR2a_11.1, hplR2a_11.2]
      have hplR2bEq : plR2b_11 = ⟨.root 2, #[], plR2b_11.ty⟩ := by cases plR2b_11; simp at hplR2b_11; simp [hplR2b_11.1, hplR2b_11.2]
      have hplR2cEq : plR2c_11 = ⟨.root 2, #[], plR2c_11.ty⟩ := by cases plR2c_11; simp at hplR2c_11; simp [hplR2c_11.1, hplR2c_11.2]
      -- nb11[0..4]
      have hN11_0 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr11_0) (rest := rest) (s := s) (w := w)
        ⟨h11B ▸ hnf, by rw [h11B, h11Blk]; exact hnb11, by rw [h11St]; exact hSt11 0 _ rfl, h11W⟩
        hc0_11 (by decide) (by rw [h11Sz]; exact hv011Lt)
      let fr11_1 := (fr11_0.setVal v0_11 (.int 0)).succ
      have hN11_1 : Steps P (specHost regionLen creations) I ⟨fr11_1 :: rest⟩ s w
          ⟨(fr11_1.setVal vKey11 (.int i)).succ :: rest⟩ s w :=
        steps_load_rootK_ds
          ⟨h11B ▸ hnf, by show fr11_0.body.blocks[fr11_0.block]? = _; rw [h11B, h11Blk]; exact hnb11,
           by show nb11.statements[fr11_0.stmt + 1]? = _; rw [h11St, ← hplR2aEq]; exact hSt11 1 _ rfl, rfl⟩
          (h11B ▸ hroots2) (succ_setVal_rootK_ds (h11B ▸ hroots2) hrt2Slot h11_r2) hcR2
          (by rw [succ_setVal_env_size, h11Sz]; exact hvKey11Lt)
      let fr11_2 := (fr11_1.setVal vKey11 (.int i)).succ
      have hlocBody : (bodyOf P entry0.locate).isSome = true := by
        unfold payloadLocateOk at hlocOk
        split at hlocOk; swap; · cases hlocOk
        rename_i hbLoc; simp [hbLoc]
      let w1 : World := stored I w locSlot 0
      obtain ⟨_, sLoc, hckLoc, hLocRet⟩ :=
        payloadLocate_sound (G := {}) (regionLen := regionLen) (creations := creations) (I := I)
          (s := s) (w := w)
          (rest := { fr11_2 with work := [.located entry0 .storage [] (.store plEnt11.ty (.int 0))], pending := some ⟨.item, #[]⟩ } :: rest)
          hlocOk hslot hi256 hcLoc
      have hN11_2 : Steps P (specHost regionLen creations) I ⟨fr11_2 :: rest⟩ s w
          ⟨fr11_2.succ :: rest⟩ sLoc w1 :=
        steps_store_solStringEntry_at (h11B ▸ info)
          ⟨h11B ▸ hnf, by show fr11_0.body.blocks[fr11_0.block]? = _; rw [h11B, h11Blk]; exact hnb11,
           by show nb11.statements[fr11_0.stmt + 1 + 1]? = _; rw [h11St]; exact hSt11 2 _ rfl, rfl⟩
          h11Pend hplEnt11B hplEnt11P hplEnt11Ty (by show fr11_0.body.entries.find? _ = _; rw [h11B]; exact hent)
          hspE hcod hpinE
          (by rw [succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 0) (j := 3) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 0) (j := 2) rfl rfl (by decide))]; exact h11_0)
          hslot (succ_setVal_env_self (fr := fr11_1) (by rw [succ_setVal_env_size, h11Sz]; exact hvKey11Lt))
          (by rw [hsv0_11V, succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 2) (j := 3) rfl rfl (by decide))]
              exact succ_setVal_env_self (fr := fr11_0) (by rw [h11Sz]; exact hv011Lt))
          (by decide) hperm hlocBody hLocRet
      -- Preserve StRel, CellsKeep, and cR2 across sLoc and sstore!
      have hrelLoc : StRel G sLoc w st := hrel.keepCells hckLoc
      have hrel1 : StRel G sLoc w1 st1 := stRel_sstore_ds hrelLoc
      have hcR2Loc : sLoc.cells[cR2]? = some (some (.int i)) :=
        (hckLoc.2.1 cR2 hcR2Lt (.inr fun ⟨_, hm, _⟩ => nomatch hm)).trans hcR2
      have hcR2LtLoc : cR2 < sLoc.cells.size := Nat.lt_of_lt_of_le hcR2Lt hckLoc.1
      have hckLoc0 : CellsKeep n0 s0 sLoc G G :=
        cellsKeep_trans_empty_ds hck hckLoc (Nat.le_trans hn0CR2 (Nat.le_of_lt hcR2Lt))
      let fr11_3 := fr11_2.succ
      have hN11_3 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr11_3) (rest := rest) (s := sLoc) (w := w1)
        ⟨h11B ▸ hnf, by show fr11_0.body.blocks[fr11_0.block]? = _; rw [h11B, h11Blk]; exact hnb11,
         by show nb11.statements[fr11_0.stmt + 1 + 1 + 1]? = _; rw [h11St]; exact hSt11 3 _ rfl, rfl⟩
        hcu0_11 (by rw [show fr11_3.env.size = fr11_2.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, h11Sz]; exact hvU011Lt)
      let fr11_4 := (fr11_3.setVal vU0_11 unitValue).succ
      have hN11_4 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr11_4) (rest := rest) (s := sLoc) (w := w1)
        ⟨h11B ▸ hnf, by show fr11_0.body.blocks[fr11_0.block]? = _; rw [h11B, h11Blk]; exact hnb11,
         by show nb11.statements[fr11_0.stmt + 1 + 1 + 1 + 1]? = _; rw [h11St]; exact hSt11 4 _ rfl, rfl⟩
        hc1_11 (by decide) (by rw [succ_setVal_env_size, show fr11_3.env.size = fr11_2.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, h11Sz]; exact hv111Lt)
      let fr11_5_raw := (fr11_4.setVal v1_11 (.int 1)).succ
      obtain ⟨fr11_5, hfr11_5Eq, h115F, h115B, h115Blk, h115St, h115W, h115Pend, h115Rts, h115Sz, h115Env, h115Sess, h115Bor, _⟩ :=
        frame_seal_ds (fr := fr11_5_raw) (f := fr.func) (b := b) (blk := 11) (st := 5) (rs := fr11_5_raw.roots) (n := b.values.size)
          h11F h11B h11Blk (by simp [fr11_5_raw, fr11_4, fr11_3, fr11_2, fr11_1, Frame.succ, Frame.setVal, h11St])
          rfl h11Pend rfl (by simp [fr11_5_raw, fr11_4, fr11_3, fr11_2, fr11_1, Frame.succ, Frame.setVal, h11Sz])
      have h115_r2 : fr11_5.roots[2]? = some (some (.cell cR2 [])) := by
        rw [h115Rts]
        have h11_r2_2 : fr11_2.roots[2]? = some (some (.cell cR2 [])) :=
          succ_setVal_rootK_ds (h11B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h11B ▸ hroots2) hrt2Slot h11_r2)
        have h11_r2_3 : fr11_3.roots[2]? = some (some (.cell cR2 [])) := h11_r2_2
        exact succ_setVal_rootK_ds (h11B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h11B ▸ hroots2) hrt2Slot h11_r2_3)
      have h115_0 : fr11_5.env[0]? = some (some (.ref (.host .storage slot none))) := by
        rw [h115Env, succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 0) (j := 5) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 0) (j := 4) rfl rfl (by decide)),
          show fr11_3.env = fr11_2.env from rfl,
          succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 0) (j := 3) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 0) (j := 2) rfl rfl (by decide))]; exact h11_0
      have h115_ow : fr11_5.env[vOldW]? = some (some (.int oldWords)) := by
        rw [h115Env, succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 1) (j := 5) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 1) (j := 4) rfl rfl (by decide)),
          show fr11_3.env = fr11_2.env from rfl,
          succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 1) (j := 3) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 1) (j := 2) rfl rfl (by decide))]; exact h11_ow
      have h115_1 : fr11_5.env[v1_11]? = some (some (.int 1)) := by
        rw [h115Env]; exact succ_setVal_env_self (fr := fr11_4)
          (by rw [succ_setVal_env_size, show fr11_3.env.size = fr11_2.env.size from rfl,
            succ_setVal_env_size, succ_setVal_env_size, h11Sz]; exact hv111Lt)
      -- nb11[5..9]
      have hN11_5 : Steps P (specHost regionLen creations) I ⟨fr11_5 :: rest⟩ sLoc w1
          ⟨(fr11_5.setVal vI1_11 (.int i)).succ :: rest⟩ sLoc w1 :=
        steps_load_rootK_ds
          ⟨h115B ▸ hnf, by rw [h115B, h115Blk]; exact hnb11, by rw [h115St, ← hplR2bEq]; exact hSt11 5 _ rfl, h115W⟩
          (h115B ▸ hroots2) h115_r2 hcR2Loc (by rw [h115Sz]; exact hvI111Lt)
      let fr11_6 := (fr11_5.setVal vI1_11 (.int i)).succ
      have hN11_6 := step_define_u256_addWrap_le_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr11_6) (rest := rest) (s := sLoc) (w := w1)
        ⟨h115B ▸ hnf, by show fr11_5.body.blocks[fr11_5.block]? = _; rw [h115B, h115Blk]; exact hnb11,
         by show nb11.statements[fr11_5.stmt + 1]? = _; rw [h115St]; exact hSt11 6 _ rfl, rfl⟩
        (by rw [hl11V]; exact succ_setVal_env_self (fr := fr11_5) (by rw [h115Sz]; exact hvI111Lt)) (by rw [hr11V, succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 5) (j := 6) rfl rfl (by decide))]; exact h115_1)
        (by show isU256Val P fr11_5.body l11.value = true; rw [h115B, hl11V]; exact htuI111)
        hiNxt256 (by rw [succ_setVal_env_size, h115Sz]; exact hvNxt11Lt)
      let fr11_7 := (fr11_6.setVal vNxt11 (.int ((i + 1 : Nat) : Int))).succ
      have hN11_7 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr11_7) (rest := rest) (s := sLoc) (w := w1)
        ⟨h115B ▸ hnf, by show fr11_5.body.blocks[fr11_5.block]? = _; rw [h115B, h115Blk]; exact hnb11,
         by show nb11.statements[fr11_5.stmt + 1 + 1]? = _; rw [h115St]; exact hSt11 7 _ rfl, rfl⟩
        (by rw [hfNxt11V]; exact succ_setVal_env_self (fr := fr11_6) (by rw [succ_setVal_env_size, h115Sz]; exact hvNxt11Lt))
        (by rw [succ_setVal_env_size, succ_setVal_env_size, h115Sz]; exact hvNxtF11Lt)
      let fr11_8 := (fr11_7.setVal vNxtF11 (.int ((i + 1 : Nat) : Int))).succ
      let sNext : InterpState := { sLoc with cells := sLoc.cells.set! cR2 (some (.int (i + 1))) }
      have hN11_8 : Steps P (specHost regionLen creations) I ⟨fr11_8 :: rest⟩ sLoc w1
          ⟨fr11_8.succ :: rest⟩ sNext w1 :=
        steps_store_rootK_ds
          ⟨h115B ▸ hnf, by show fr11_5.body.blocks[fr11_5.block]? = _; rw [h115B, h115Blk]; exact hnb11,
           by show nb11.statements[fr11_5.stmt + 1 + 1 + 1]? = _; rw [h115St, ← hplR2cEq]; exact hSt11 8 _ rfl, rfl⟩
          (h115B ▸ hroots2) (succ_setVal_rootK_ds (h115B ▸ hroots2) hrt2Slot
            (succ_setVal_rootK_ds (h115B ▸ hroots2) hrt2Slot
              (succ_setVal_rootK_ds (h115B ▸ hroots2) hrt2Slot h115_r2)))
          (by rw [hsvNxt11V]; exact succ_setVal_env_self (fr := fr11_7) (by rw [succ_setVal_env_size, succ_setVal_env_size, h115Sz]; exact hvNxtF11Lt))
          hcR2LtLoc
      let fr11_9 := fr11_8.succ
      have hN11_9 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr11_9) (rest := rest) (s := sNext) (w := w1)
        ⟨h115B ▸ hnf, by show fr11_5.body.blocks[fr11_5.block]? = _; rw [h115B, h115Blk]; exact hnb11,
         by show nb11.statements[fr11_5.stmt + 1 + 1 + 1 + 1]? = _; rw [h115St]; exact hSt11 9 _ rfl, rfl⟩
        hcu1_11 (by rw [show fr11_9.env.size = fr11_8.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h115Sz]; exact hvU111Lt)
      let fr11_10 := (fr11_9.setVal vU1_11 unitValue).succ
      have hG10 : StepTo P (specHost regionLen creations) I ⟨fr11_10 :: rest⟩ sNext w1
          ⟨{ fr11_10 with block := 10, stmt := 0, work := [] } :: rest⟩ sNext w1 := by
        have h := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
          (fr := fr11_10) (blk := nb11) (tgtBlk := nb10) (tgt := t10_11)
          (rest := rest) (s := sNext) (w := w1)
          (h115B ▸ hnf) (by show fr11_5.body.blocks[fr11_5.block]? = _; rw [h115B, h115Blk]; exact hnb11)
          (by show nb11.statements[fr11_5.stmt + 1 + 1 + 1 + 1 + 1]? = none; rw [h115St]; exact hSt11End) rfl htm11
          (by show fr11_5.body.blocks[t10_11.block]? = some nb10; rw [h115B, ht10_11B]; exact hnb10) hp10 ht10_11A
        simpa [ht10_11B] using h
      let frNext : Frame := { fr11_10 with block := 10, stmt := 0, work := [] }
      have hrelNext : StRel G sNext w1 st1 := stRel_setCell_fresh_ds hrel1 hn0CR2 hobjN0
      have hckNext : CellsKeep n0 s0 sNext G G :=
        cellsKeep_setCell_fresh_ds hckLoc0 hn0CR2 hcR2LtLoc hobjN0
      have hcR2LtNext : cR2 < sNext.cells.size := by simpa [sNext, Array.size_set!] using hcR2LtLoc
      have hcR2Next : sNext.cells[cR2]? = some (some (.int (i + 1))) := by
        simp [sNext, hcR2LtLoc]
      have hfrNext_r2 : frNext.roots[2]? = some (some (.cell cR2 [])) := by
        show fr11_10.roots[2]? = _
        have h1 : fr11_8.roots[2]? = some (some (.cell cR2 [])) :=
          succ_setVal_rootK_ds (h115B ▸ hroots2) hrt2Slot
            (succ_setVal_rootK_ds (h115B ▸ hroots2) hrt2Slot
              (succ_setVal_rootK_ds (h115B ▸ hroots2) hrt2Slot h115_r2))
        have h2 : fr11_9.roots[2]? = some (some (.cell cR2 [])) := h1
        exact succ_setVal_rootK_ds (h115B ▸ hroots2) hrt2Slot h2
      have hfrNext_0 : frNext.env[0]? = some (some (.ref (.host .storage slot none))) := by
        show fr11_10.env[0]? = _
        rw [succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 0) (j := 9) rfl rfl (by decide)),
          show fr11_9.env = fr11_8.env from rfl,
          succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 0) (j := 8) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 0) (j := 7) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 0) (j := 6) rfl rfl (by decide))]; exact h115_0
      have hfrNext_ow : frNext.env[vOldW]? = some (some (.int oldWords)) := by
        show fr11_10.env[vOldW]? = _
        rw [succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 1) (j := 9) rfl rfl (by decide)),
          show fr11_9.env = fr11_8.env from rfl,
          succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 1) (j := 8) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 1) (j := 7) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd11 (i := 1) (j := 6) rfl rfl (by decide))]; exact h115_ow
      have hStepsIter : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨frNext :: rest⟩ sNext w1 := by
        have hA : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr11_0 :: rest⟩ s w := by
          rw [← hfr11_0Eq]; exact hN10_0.trans (.step hN10_1 (.step hN10_2 (.single hBr11)))
        have hB : Steps P (specHost regionLen creations) I ⟨fr11_0 :: rest⟩ s w ⟨fr11_5 :: rest⟩ sLoc w1 := by
          rw [← hfr11_5Eq]; exact .step hN11_0 (hN11_1.trans (hN11_2.trans (.step hN11_3 (.single hN11_4))))
        have hC : Steps P (specHost regionLen creations) I ⟨fr11_5 :: rest⟩ sLoc w1 ⟨frNext :: rest⟩ sNext w1 :=
          hN11_5.trans (.step hN11_6 (.step hN11_7 (hN11_8.trans (.step hN11_9 (.single hG10)))))
        exact hA.trans (hB.trans hC)
      obtain ⟨s', w', st', frRet, hoRet, hrel', hck', hStepsRest, hRet⟩ :=
        ih (i + 1) sNext w1 st1 o
          (((envB0.insert vLocC (.agg [.int 256 locSlot, .int 256 0])).insert vSlotIC (.int 256 locSlot)).insert vNextCPhi (.int 256 (i + 1)))
          bidClearBody frNext (by omega)
          (.inr ⟨rfl, by simp only [evalOp, Std.TreeMap.getElem?_insert_self]⟩)
          (by simp only [evalOp,
                env_get_ne (nodup_ne_ds hndCB (i := 5) (j := 0) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndCB (i := 4) (j := 0) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndCB (i := 3) (j := 0) rfl rfl (by decide))]; exact hB0_slot)
          (by simp only [evalOp,
                env_get_ne (nodup_ne_ds hndCB (i := 5) (j := 1) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndCB (i := 4) (j := 1) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndCB (i := 3) (j := 1) rfl rfl (by decide))]; exact hB0_ow)
          hrelNext hckNext hcR2LtNext hcR2Next
          (by simp only [frNext, fr11_10, fr11_9, fr11_8, fr11_7, fr11_6, Frame.setVal, Frame.succ, h115B])
          rfl rfl rfl
          (by simp only [frNext, fr11_10, fr11_9, fr11_8, fr11_7, fr11_6, Frame.setVal, Frame.succ, h115Pend])
          (by show fr11_10.env.size = _; rw [succ_setVal_env_size, show fr11_9.env.size = fr11_8.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h115Sz])
          (by change fr11_5.sessions = #[]; rw [h115Sess]; change fr11_0.sessions = #[]; rw [h11Sess]; exact hfrSess)
          (by change fr11_5.borrows = #[]; rw [h115Bor]; change fr11_0.borrows = #[]; rw [h11Bor]; exact hfrBor)
          hfrNext_r2 hfrNext_0 hfrNext_ow hblksNext
      exact ⟨s', w', st', frRet, hoRet, hrel', hck', hStepsIter.trans hStepsRest, hRet⟩
    · -- Exit: ¬(i < oldWords)
      exact ih i s w st o env prev fr (by omega) hprev hEvSlot hEvOW hrel hck hcR2Lt hcR2
        hfrB hfrBlk hfrSt hfrW hfrPend hfrSz hfrSess hfrBor hfrR2 hfr0 hfrOW hblks

/-! ## Section 3: Long-String Payload Store Loop (`bLongLoop` / `bLongBody` ↔ `nb7` / `nb8` / `nb9`) -/

private theorem dynStringStore_longLoop {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {b : Body} {entry0 : EntryLocate} {payTy : TypeId}
    {slot len newWords baseOff objBlk : Nat} {e : HeapEntry}
    {vSlot vSliceObj vOldWords vNewWords vIdxL vNextLPhi vCL vOffL vPwL vLocL vSlotIL : Nat}
    {locTyp : Fe.Sonatina.Ty}
    {pwU locU : String} {pwN : FuncId}
    {bidNewLong bidLongLoop bidLongBody bidLongExit prevLongExit bidTailJoin : Nat}
    {bLongLoop bLongBody : HBlock}
    {nb6 nb7 nb8 nb9 : Block}
    {vSp vSpF vOldW : ValueId}
    {sid7_0 sid7_1 sid7_2 sid7_3 : Nat} {vI7 vIF7 vNw7 vLt7 : ValueId}
    {plR1_7 plR0_7 : Fe.IR.Place} {md7a md7b : ReadMode} {fI7 l7 r7 cnd7 : Fe.IR.Operand}
    {t8 t9 : Fe.IR.Successor}
    {sid8_0 sid8_1 sid8_2 sid8_3 sid8_4 sid8_5 sid8_6 sid8_7 sid8_8 sid8_9 sid8_10 sid8_11 sid8_12 sid8_13 sid8_14 : Nat}
    {vI0_8 vIF0_8 v32_8 vOff_8 vMS_8 vPw_8 vKey_8 vU0_8 v1_8 vI1_8 vNxt_8 vNxtF_8 vU1_8 : ValueId}
    {c32_8 cu0_8 c1_8 cu1_8 : SConst}
    {plR1a_8 plSp_8 plR1b_8 plEnt_8 plR1c_8 plR1d_8 : Fe.IR.Place}
    {md8a md8b md8c : ReadMode}
    {fI0_8 l8_1 r8_1 svPw_8 l8_2 r8_2 fNxt_8 svNxt_8 : Fe.IR.Operand}
    {csPw_8 : String} {aPw_8 : Array Fe.IR.Operand} {ePw_8 : Array Fe.IR.EffectArg}
    {t7_8 : Fe.IR.Successor}
    {sid9_0 sid9_1 sid9_2 : Nat} {vU0_9 vU1_9 : ValueId} {cu0_9 : SConst} {fu0_9 : Fe.IR.Operand} {t6_9 : Fe.IR.Successor}
    {rt0 rt1 rt2 : RootInfo} {cR0 cR1 cR2 cSl n0 : Nat} {G : W} {s0 : InterpState}
    {suspSpan : Frame} {rest : List Frame}
    (info : SolStringStorageInfo P b 0 payTy)
    (hperm : I.perm = true) (hslot : slot < 2 ^ 256)
    (he : e ∈ G.heap) (hfit : baseOff + len ≤ e.len)
    (hwrE : ∀ j < len, Written G e.block (baseOff + j))
    (hbaseOff : baseOff + len < 2 ^ 256)
    (hNW : newWords * 32 < 2 ^ 256)
    (hroots0 : b.roots[0]? = some rt0) (hrt0Slot : isRootSlot rt0 = true)
    (hroots1 : b.roots[1]? = some rt1) (hrt1Slot : isRootSlot rt1 = true)
    (hroots2 : b.roots[2]? = some rt2) (hrt2Slot : isRootSlot rt2 = true)
    (hent : b.entries.find? (·.collection == payTy) = some entry0)
    (hspE : entry0.space = some .storage) (hcod : entry0.codec = none)
    (hpinE : P.types[entry0.entryTy]?.map (·.pinned) = some none)
    (hn0CR1 : n0 ≤ cR1) (hcR0Ne1 : cR0 ≠ cR1) (_hcR2Ne1 : cR2 ≠ cR1) (hcSlNe1 : cSl ≠ cR1)
    (hobjN0 : ∀ e' ∈ G.objs, e'.cell < n0)
    (hcapSpF : hasCapTargetDS P b vSpF = true)
    (hnf : NoFlags b)
    -- U blocks
    (hbLL : f.block? bidLongLoop = some bLongLoop)
    (hbLLP : bLongLoop.phis = [⟨vIdxL, .int 256, [(.imm 256 0, bidNewLong), (.var vNextLPhi, bidLongBody)]⟩])
    (hbLLB : bLongLoop.body = [⟨[(vCL, .int 1)], .base (.cmp .lt (.var vIdxL) (.var vNewWords))⟩])
    (hbLLT : bLongLoop.term = .base (.br (.var vCL) bidLongBody bidLongExit))
    (hbidNe : bidNewLong ≠ bidLongBody)
    (hndLL : [vSlot, vSliceObj, vOldWords, vNewWords, vIdxL, vCL].Nodup)
    (hbLB : f.block? bidLongBody = some bLongBody) (hbLBP : bLongBody.phis = [])
    (hbLBB : bLongBody.body =
      [⟨[(vOffL, .int 256)], .base (.bin .mul (.var vIdxL) (.imm 256 32))⟩,
       ⟨[(vPwL, .int 256)], .base (.call pwU [.var vSliceObj, .var vOffL])⟩,
       ⟨[(vLocL, locTyp)], .base (.call locU [.var vSlot, .var vSlot, .var vIdxL])⟩,
       ⟨[(vSlotIL, .int 256)], .extractConst (.var vLocL) 0⟩,
       ⟨[], .base (.evm .sstore [.var vSlotIL, .var vPwL])⟩,
       ⟨[(vNextLPhi, .int 256)], .base (.bin .add (.var vIdxL) (.imm 256 1))⟩])
    (hbLBT : bLongBody.term = .base (.jump bidLongLoop))
    (hndLB : [vSlot, vSliceObj, vOldWords, vNewWords, vIdxL, vOffL, vPwL, vLocL, vSlotIL, vNextLPhi].Nodup)
    (hskipExit : skipEmptyJumps f 8 bidLongLoop bidLongExit = some (prevLongExit, bidTailJoin))
    -- N blocks
    (hnb6 : b.blocks[6]? = some nb6) (hnb7 : b.blocks[7]? = some nb7)
    (hnb8 : b.blocks[8]? = some nb8) (hnb9 : b.blocks[9]? = some nb9)
    (hp6 : nb6.params = #[]) (hp7 : nb7.params = #[]) (hp8 : nb8.params = #[]) (hp9 : nb9.params = #[])
    (hss7 : nb7.statements.toList =
      [⟨sid7_0, .define vI7 (.load plR1_7 md7a)⟩,
       ⟨sid7_1, .define vIF7 (.forward fI7)⟩,
       ⟨sid7_2, .define vNw7 (.load plR0_7 md7b)⟩,
       ⟨sid7_3, .define vLt7 (.binary (.comp .lt) l7 r7)⟩])
    (htm7 : nb7.terminator = .branch cnd7 t8 t9)
    (hvI7Lt : vI7 < b.values.size) (hvIF7Lt : vIF7 < b.values.size) (hvNw7Lt : vNw7 < b.values.size) (hvLt7Lt : vLt7 < b.values.size)
    (hnd7 : [0, vSp, vSpF, vOldW, vI7, vIF7, vNw7, vLt7].Nodup)
    (htuIF7 : isU256Val P b vIF7 = true)
    (hplR1_7 : plR1_7.base = .root 1 ∧ plR1_7.path = #[]) (hfI7V : fI7.value = vI7)
    (hplR0_7 : plR0_7.base = .root 0 ∧ plR0_7.path = #[])
    (hl7V : l7.value = vIF7) (hr7V : r7.value = vNw7) (hcnd7V : cnd7.value = vLt7)
    (ht8B : t8.block = 8) (ht8A : t8.args = #[]) (ht9B : t9.block = 9) (ht9A : t9.args = #[])
    (hss8 : nb8.statements.toList =
      [⟨sid8_0, .define vI0_8 (.load plR1a_8 md8a)⟩,
       ⟨sid8_1, .define vIF0_8 (.forward fI0_8)⟩,
       ⟨sid8_2, .define v32_8 (.const c32_8)⟩,
       ⟨sid8_3, .define vOff_8 (.binary (.mul .wrapping) l8_1 r8_1)⟩,
       ⟨sid8_4, .define vMS_8 (.makeView plSp_8 .read)⟩,
       ⟨sid8_5, .define vPw_8 (.call csPw_8 pwN aPw_8 ePw_8)⟩,
       ⟨sid8_6, .define vKey_8 (.load plR1b_8 md8b)⟩,
       ⟨sid8_7, .store plEnt_8 svPw_8⟩,
       ⟨sid8_8, .define vU0_8 (.const cu0_8)⟩,
       ⟨sid8_9, .define v1_8 (.const c1_8)⟩,
       ⟨sid8_10, .define vI1_8 (.load plR1c_8 md8c)⟩,
       ⟨sid8_11, .define vNxt_8 (.binary (.add .wrapping) l8_2 r8_2)⟩,
       ⟨sid8_12, .define vNxtF_8 (.forward fNxt_8)⟩,
       ⟨sid8_13, .store plR1d_8 svNxt_8⟩,
       ⟨sid8_14, .define vU1_8 (.const cu1_8)⟩])
    (htm8 : nb8.terminator = .goto t7_8)
    (hvI08Lt : vI0_8 < b.values.size) (hvIF08Lt : vIF0_8 < b.values.size) (hv328Lt : v32_8 < b.values.size)
    (hvOff8Lt : vOff_8 < b.values.size) (hvMS8Lt : vMS_8 < b.values.size) (hvPw8Lt : vPw_8 < b.values.size)
    (hvKey8Lt : vKey_8 < b.values.size) (hvU08Lt : vU0_8 < b.values.size) (hv18Lt : v1_8 < b.values.size)
    (hvI18Lt : vI1_8 < b.values.size) (hvNxt8Lt : vNxt_8 < b.values.size) (hvNxtF8Lt : vNxtF_8 < b.values.size)
    (hvU18Lt : vU1_8 < b.values.size)
    (hnd8 : [0, vSp, vSpF, vOldW, vI0_8, vIF0_8, v32_8, vOff_8, vMS_8, vPw_8, vKey_8, vU0_8, v1_8, vI1_8, vNxt_8, vNxtF_8, vU1_8].Nodup)
    (htuIF08 : isU256Val P b vIF0_8 = true) (htuI18 : isU256Val P b vI1_8 = true)
    (hplR1a_8 : plR1a_8.base = .root 1 ∧ plR1a_8.path = #[]) (hfI08V : fI0_8.value = vI0_8)
    (hc32_8 : sconstInt? P c32_8 = some 32) (hl81V : l8_1.value = vIF0_8) (hr81V : r8_1.value = v32_8)
    (hplSp_8 : plSp_8.base = .capabilityTarget vSpF ∧ plSp_8.path = #[])
    (haPw8 : callArgsIs aPw_8 ePw_8 [vMS_8, vOff_8] = true)
    (hplR1b_8 : plR1b_8.base = .root 1 ∧ plR1b_8.path = #[])
    (hplEnt8B : plEnt_8.base = .capabilityTarget 0) (hplEnt8P : plEnt_8.path.toList = [.field 0, .entry vKey_8])
    (hplEnt8Ty : isIntTy P plEnt_8.ty 256 false = true) (hsvPw8V : svPw_8.value = vPw_8)
    (hcu0_8 : sconstUnitIs cu0_8 = true) (hc1_8 : sconstInt? P c1_8 = some 1)
    (hplR1c_8 : plR1c_8.base = .root 1 ∧ plR1c_8.path = #[])
    (hl82V : l8_2.value = vI1_8) (hr82V : r8_2.value = v1_8) (hfNxt8V : fNxt_8.value = vNxt_8)
    (hplR1d_8 : plR1d_8.base = .root 1 ∧ plR1d_8.path = #[]) (hsvNxt8V : svNxt_8.value = vNxtF_8)
    (hcu1_8 : sconstUnitIs cu1_8 = true) (ht78B : t7_8.block = 7) (ht78A : t7_8.args = #[])
    (hss9 : nb9.statements.toList =
      [⟨sid9_0, .end vSp⟩, ⟨sid9_1, .define vU0_9 (.const cu0_9)⟩, ⟨sid9_2, .define vU1_9 (.forward fu0_9)⟩])
    (htm9 : nb9.terminator = .goto t6_9)
    (hvU09Lt : vU0_9 < b.values.size) (hvU19Lt : vU1_9 < b.values.size)
    (hnd9 : [0, vOldW, vU0_9, vU1_9].Nodup)
    (hcu0_9 : sconstUnitIs cu0_9 = true) (hfu09V : fu0_9.value = vU0_9)
    (ht69B : t6_9.block = 6) (ht69A : t6_9.args = #[])
    -- Callees + slide
    (hpwOk : payloadWordOk P S.module pwU pwN = true)
    (hlocOk : payloadLocateOk P S.module locU entry0.locate = true)
    (hslide : ∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
      cEnd.pending = some ⟨.slide, #[]⟩ → NoFlags cEnd.body →
      (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
      Steps P (specHost regionLen creations) I ⟨suspSpan :: cEnd :: restE⟩ sE wE
        ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) :
    ∀ (rem i : Nat) (s : InterpState) (w : World) (st : Fe.Sonatina.H.State) (o : FOut)
      (env : HEnv) (prev : Nat) (fr : Frame),
      newWords - i ≤ rem →
      ((prev = bidNewLong ∧ i = 0) ∨
       (prev = bidLongBody ∧ evalOp env (.var vNextLPhi) = some (.int 256 i))) →
      evalOp env (.var vSlot) = some (.int 256 slot) →
      evalOp env (.var vSliceObj) = some (.ptr objBlk 0) →
      evalOp env (.var vOldWords) = some (.int 256 (match fr.env[vOldW]? with | some (some (.int ow)) => ow.toNat | _ => 0)) →
      evalOp env (.var vNewWords) = some (.int 256 newWords) →
      StRel G s w st →
      ObjBlock st objBlk 64 →
      (st.cellsAt objBlk 0 32).all Fe.Sonatina.H.MByte.written = true →
      (st.cellsAt objBlk 32 32).all Fe.Sonatina.H.MByte.written = true →
      st.load objBlk 0 (.int 256) = some (.ptr e.block baseOff) →
      st.load objBlk 32 (.int 256) = some (.int 256 len) →
      CellsKeep n0 s0 s G G →
      cR0 < s.cells.size → s.cells[cR0]? = some (some (.int newWords)) →
      cR1 < s.cells.size → s.cells[cR1]? = some (some (.int i)) →
      cR2 < s.cells.size →
      cSl < s.cells.size → s.cells[cSl]? = some (some (.agg #[.ptr (e.addr + baseOff), .int len])) →
      fr.body = b → fr.block = 7 → fr.stmt = 0 → fr.work = [] → fr.pending = none →
      fr.env.size = b.values.size → fr.sessions = #[(vSp, suspSpan, #[])] → fr.borrows = #[] →
      fr.roots[0]? = some (some (.cell cR0 [])) →
      fr.roots[1]? = some (some (.cell cR1 [])) →
      fr.roots[2]? = some (some (.cell cR2 [])) →
      fr.env[0]? = some (some (.ref (.host .storage slot none))) →
      fr.env[vSpF]? = some (some (.ref (.cell cSl []))) →
      (∃ ow : Nat, fr.env[vOldW]? = some (some (.int ow))) →
      ExecBlocks S I f env (some prev) bidLongLoop st o →
      ∃ s' w' st' env' fr6,
        StRel G s' w' st' ∧
        CellsKeep n0 s0 s' G G ∧
        cR0 < s'.cells.size ∧ s'.cells[cR0]? = some (some (.int newWords)) ∧
        cR2 < s'.cells.size ∧
        evalOp env' (.var vSlot) = some (.int 256 slot) ∧
        evalOp env' (.var vOldWords) = some (.int 256 (match fr.env[vOldW]? with | some (some (.int ow)) => ow.toNat | _ => 0)) ∧
        evalOp env' (.var vNewWords) = some (.int 256 newWords) ∧
        ExecBlocks S I f env' (some prevLongExit) bidTailJoin st' o ∧
        Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr6 :: rest⟩ s' w' ∧
        fr6.body = b ∧ fr6.block = 6 ∧ fr6.stmt = 0 ∧ fr6.work = [] ∧ fr6.pending = none ∧
        fr6.env.size = b.values.size ∧ fr6.sessions = #[] ∧ fr6.borrows = #[] ∧
        fr6.roots[0]? = some (some (.cell cR0 [])) ∧
        fr6.roots[2]? = some (some (.cell cR2 [])) ∧
        fr6.env[0]? = some (some (.ref (.host .storage slot none))) ∧
        fr6.env[vOldW]? = fr.env[vOldW]? := by
  intro rem
  induction rem with
  | zero =>
    intro i s w st o env prev fr hrem hprev hEvSlot hEvSl hEvOW hEvNW hrel hobj hwr0 hwr1 hld0 hld1
      hck hcR0Lt hcR0 hcR1Lt hcR1 hcR2Lt hcSlLt hcSl
      hfrB hfrBlk hfrSt hfrW hfrPend hfrSz hfrSess hfrBor hfrR0 hfrR1 hfrR2 hfr0 hfrSpF hfrOWEx hblks
    have hiGe : ¬(i < newWords) := by omega
    obtain ⟨boLL, hbmLL, hresLL⟩ := hblocks_step_phi1_2 (val := .int 256 i) (hrun := hblks) hbLL hbLLP (by
      rcases hprev with ⟨rfl, rfl⟩ | ⟨rfl, hnx⟩
      · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp]
      · simp only [beq_eq_false_iff_ne.mpr hbidNe.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          Option.bind_some, hnx])
    rw [hbLLB] at hbmLL
    let envLL0 : HEnv := env.insert vIdxL (.int 256 i)
    obtain ⟨envLL1, hbvLL1, hbmLL2⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st) hbmLL (by
      show stepInst S.ctx I envLL0 st _ = _
      simp only [stepInst, evalOp, envLL0, Std.TreeMap.getElem?_insert_self,
        env_get_ne (nodup_ne_ds hndLL (i := 4) (j := 3) rfl rfl (by decide)),
        show env[vNewWords]? = some (.int 256 newWords) from hEvNW,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
        Fe.Sonatina.CmpOp.eval, beq_self_eq_true, hiGe, decide_false, Bool.false_eq_true, ↓reduceIte])
    have henvLL1 := bindVals_one_eq hbvLL1; subst henvLL1
    have hboLL := hbody_nil_eq hbmLL2; subst hboLL; dsimp only at hresLL
    have hblksEx := hblocks_br_next_ds (cond := false) hbLLT
      (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hresLL
    simp only [Bool.false_eq_true, ↓reduceIte] at hblksEx
    have hblksTJ := skipEmptyJumps_exec hskipExit hblksEx
    -- N: nb7 (lt false) -> nb9 (end vSp, unit, forward, goto 6)
    have hSt7 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid7_0, .define vI7 (.load plR1_7 md7a)⟩,
          ⟨sid7_1, .define vIF7 (.forward fI7)⟩,
          ⟨sid7_2, .define vNw7 (.load plR0_7 md7b)⟩,
          ⟨sid7_3, .define vLt7 (.binary (.comp .lt) l7 r7)⟩][k]? = some st_k) →
        nb7.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss7]; exact hk
    have hSt7End : nb7.statements[4]? = none := by rw [← Array.getElem?_toList, hss7]; rfl
    have hplR1_7Eq : plR1_7 = ⟨.root 1, #[], plR1_7.ty⟩ := by cases plR1_7; simp at hplR1_7; simp [hplR1_7.1, hplR1_7.2]
    have hplR0_7Eq : plR0_7 = ⟨.root 0, #[], plR0_7.ty⟩ := by cases plR0_7; simp at hplR0_7; simp [hplR0_7.1, hplR0_7.2]
    have hN7_0 : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨(fr.setVal vI7 (.int i)).succ :: rest⟩ s w :=
      steps_load_rootK_ds
        ⟨hfrB ▸ hnf, by rw [hfrB, hfrBlk]; exact hnb7, by rw [hfrSt, ← hplR1_7Eq]; exact hSt7 0 _ rfl, hfrW⟩
        (hfrB ▸ hroots1) hfrR1 hcR1 (by rw [hfrSz]; exact hvI7Lt)
    let fr7_1 := (fr.setVal vI7 (.int i)).succ
    have hN7_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr7_1) (rest := rest) (s := s) (w := w)
      ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7,
       by show nb7.statements[fr.stmt + 1]? = _; rw [hfrSt]; exact hSt7 1 _ rfl, rfl⟩
      (by rw [hfI7V]; exact succ_setVal_env_self (fr := fr) (by rw [hfrSz]; exact hvI7Lt))
      (by rw [succ_setVal_env_size, hfrSz]; exact hvIF7Lt)
    let fr7_2 := (fr7_1.setVal vIF7 (.int i)).succ
    have hN7_2 : Steps P (specHost regionLen creations) I ⟨fr7_2 :: rest⟩ s w
        ⟨(fr7_2.setVal vNw7 (.int newWords)).succ :: rest⟩ s w :=
      steps_load_rootK_ds
        ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7,
         by show nb7.statements[fr.stmt + 1 + 1]? = _; rw [hfrSt, ← hplR0_7Eq]; exact hSt7 2 _ rfl, rfl⟩
        (hfrB ▸ hroots0) (succ_setVal_rootK_ds (hfrB ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (hfrB ▸ hroots0) hrt0Slot hfrR0))
        hcR0 (by rw [succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvNw7Lt)
    let fr7_3 := (fr7_2.setVal vNw7 (.int newWords)).succ
    have hN7_3 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr7_3) (rest := rest) (s := s) (w := w)
      ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7,
       by show nb7.statements[fr.stmt + 1 + 1 + 1]? = _; rw [hfrSt]; exact hSt7 3 _ rfl, rfl⟩
      (by rw [hl7V, succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 5) (j := 6) rfl rfl (by decide))]
          exact succ_setVal_env_self (fr := fr7_1) (by rw [succ_setVal_env_size, hfrSz]; exact hvIF7Lt))
      (by rw [hr7V]; exact succ_setVal_env_self (fr := fr7_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvNw7Lt))
      (by show isU256Val P fr.body l7.value = true; rw [hfrB, hl7V]; exact htuIF7)
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvLt7Lt)
    have hcmpF : Fe.Sem.IntTy.compare .lt (i : Int) (newWords : Int) = false := by
      simp [Fe.Sem.IntTy.compare]; omega
    rw [hcmpF] at hN7_3
    let fr7_4 := (fr7_3.setVal vLt7 (.bool false)).succ
    have hBr9 : StepTo P (specHost regionLen creations) I ⟨fr7_4 :: rest⟩ s w
        ⟨{ fr7_4 with block := 9, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr7_4) (blk := nb7) (tgtBlk := nb9) (cnd := cnd7) (tT := t8) (tF := t9) (cond := false)
        (rest := rest) (s := s) (w := w)
        (hfrB ▸ hnf) (by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7)
        (by show nb7.statements[fr.stmt + 1 + 1 + 1 + 1]? = none; rw [hfrSt]; exact hSt7End) rfl htm7
        (by rw [hcnd7V]; exact succ_setVal_env_self (fr := fr7_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvLt7Lt))
        (by show fr.body.blocks[t9.block]? = some nb9; rw [hfrB, ht9B]; exact hnb9) hp9 ht9A
      simpa [ht9B] using h
    let fr9_0_raw : Frame := { fr7_4 with block := 9, stmt := 0, work := [] }
    obtain ⟨fr9_0, hfr9_0Eq, _, h9B, h9Blk, h9St, h9W, h9Pend, h9Rts, h9Sz, h9Env, h9Sess, h9Bor, _⟩ :=
      frame_seal_ds (fr := fr9_0_raw) (f := fr.func) (b := b) (blk := 9) (st := 0) (rs := fr9_0_raw.roots) (n := b.values.size)
        rfl hfrB rfl rfl rfl hfrPend rfl
        (by simp only [fr9_0_raw, fr7_4, fr7_3, fr7_2, fr7_1, succ_setVal_env_size, hfrSz])
    have h9SessEq : fr9_0.sessions = #[(vSp, suspSpan, #[])] := by
      rw [h9Sess]; exact hfrSess
    have h9BorEq : fr9_0.borrows = #[] := by
      rw [h9Bor]; exact hfrBor
    have h9_r0 : fr9_0.roots[0]? = some (some (.cell cR0 [])) := by
      rw [h9Rts]
      exact succ_setVal_rootK_ds (x := .bool false) (hfrB ▸ hroots0) hrt0Slot
        (succ_setVal_rootK_ds (hfrB ▸ hroots0) hrt0Slot
          (succ_setVal_rootK_ds (hfrB ▸ hroots0) hrt0Slot
            (succ_setVal_rootK_ds (hfrB ▸ hroots0) hrt0Slot hfrR0)))
    have h9_r2 : fr9_0.roots[2]? = some (some (.cell cR2 [])) := by
      rw [h9Rts]
      exact succ_setVal_rootK_ds (x := .bool false) (hfrB ▸ hroots2) hrt2Slot
        (succ_setVal_rootK_ds (hfrB ▸ hroots2) hrt2Slot
          (succ_setVal_rootK_ds (hfrB ▸ hroots2) hrt2Slot
            (succ_setVal_rootK_ds (hfrB ▸ hroots2) hrt2Slot hfrR2)))
    have h9_0 : fr9_0.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h9Env, succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 0) (j := 7) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 0) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 0) (j := 5) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 0) (j := 4) rfl rfl (by decide))]; exact hfr0
    have h9_ow : fr9_0.env[vOldW]? = fr.env[vOldW]? := by
      rw [h9Env, succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 3) (j := 7) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 3) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 3) (j := 5) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 3) (j := 4) rfl rfl (by decide))]
    have hSt9 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid9_0, .end vSp⟩, ⟨sid9_1, .define vU0_9 (.const cu0_9)⟩, ⟨sid9_2, .define vU1_9 (.forward fu0_9)⟩][k]? = some st_k) →
        nb9.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss9]; exact hk
    have hSt9End : nb9.statements[3]? = none := by rw [← Array.getElem?_toList, hss9]; rfl
    have hN9_0 : Steps P (specHost regionLen creations) I ⟨fr9_0 :: rest⟩ s w
        ⟨{ fr9_0 with sessions := #[], pending := none, work := [] }.succ :: rest⟩ s w :=
      steps_end_session ⟨h9B ▸ hnf, by rw [h9B, h9Blk]; exact hnb9, by rw [h9St]; exact hSt9 0 _ rfl, h9W⟩
        h9SessEq
        (hslide { fr9_0 with sessions := #[], pending := some ⟨.slide, #[]⟩ } s w rest rfl
          (h9B ▸ hnf) ⟨nb9, _, by rw [show ({ fr9_0 with sessions := #[], pending := some ⟨.slide, #[]⟩ } : Frame).body = b from h9B,
            show ({ fr9_0 with sessions := #[], pending := some ⟨.slide, #[]⟩ } : Frame).block = 9 from h9Blk]; exact hnb9,
            by rw [show ({ fr9_0 with sessions := #[], pending := some ⟨.slide, #[]⟩ } : Frame).stmt = 0 from h9St]; exact hSt9 0 _ rfl⟩)
    let fr9_1 : Frame := { fr9_0 with sessions := #[], pending := none, work := [] }.succ
    have hN9_1 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr9_1) (rest := rest) (s := s) (w := w)
      ⟨h9B ▸ hnf, by show fr9_0.body.blocks[fr9_0.block]? = _; rw [h9B, h9Blk]; exact hnb9,
       by show nb9.statements[fr9_0.stmt + 1]? = _; rw [h9St]; exact hSt9 1 _ rfl, rfl⟩
      hcu0_9 (by rw [show fr9_1.env.size = fr9_0.env.size from rfl, h9Sz]; exact hvU09Lt)
    let fr9_2 := (fr9_1.setVal vU0_9 unitValue).succ
    have hN9_2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr9_2) (rest := rest) (s := s) (w := w)
      ⟨h9B ▸ hnf, by show fr9_0.body.blocks[fr9_0.block]? = _; rw [h9B, h9Blk]; exact hnb9,
       by show nb9.statements[fr9_0.stmt + 1 + 1]? = _; rw [h9St]; exact hSt9 2 _ rfl, rfl⟩
      (by rw [hfu09V]; exact succ_setVal_env_self (fr := fr9_1) (by rw [show fr9_1.env.size = fr9_0.env.size from rfl, h9Sz]; exact hvU09Lt))
      (by rw [succ_setVal_env_size, show fr9_1.env.size = fr9_0.env.size from rfl, h9Sz]; exact hvU19Lt)
    let fr9_3 := (fr9_2.setVal vU1_9 unitValue).succ
    have hG6 : StepTo P (specHost regionLen creations) I ⟨fr9_3 :: rest⟩ s w
        ⟨{ fr9_3 with block := 6, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr9_3) (blk := nb9) (tgtBlk := nb6) (tgt := t6_9)
        (rest := rest) (s := s) (w := w)
        (h9B ▸ hnf) (by show fr9_0.body.blocks[fr9_0.block]? = _; rw [h9B, h9Blk]; exact hnb9)
        (by show nb9.statements[fr9_0.stmt + 1 + 1 + 1]? = none; rw [h9St]; exact hSt9End) rfl htm9
        (by show fr9_0.body.blocks[t6_9.block]? = some nb6; rw [h9B, ht69B]; exact hnb6) hp6 ht69A
      simpa [ht69B] using h
    let fr6 : Frame := { fr9_3 with block := 6, stmt := 0, work := [] }
    have hSteps9 : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr6 :: rest⟩ s w := by
      have hA : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr9_0 :: rest⟩ s w := by
        rw [← hfr9_0Eq]; exact hN7_0.trans (.step hN7_1 (hN7_2.trans (.step hN7_3 (.single hBr9))))
      exact hA.trans (hN9_0.trans (.step hN9_1 (.step hN9_2 (.single hG6))))
    have h91_r0 : fr9_1.roots[0]? = some (some (.cell cR0 [])) := h9_r0
    have h91_r2 : fr9_1.roots[2]? = some (some (.cell cR2 [])) := h9_r2
    exact ⟨s, w, st, envLL0.insert vCL (.int 1 0), fr6, hrel, hck, hcR0Lt, hcR0, hcR2Lt,
      by simp only [evalOp, envLL0, env_get_ne (nodup_ne_ds hndLL (i := 5) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndLL (i := 4) (j := 0) rfl rfl (by decide))]; exact hEvSlot,
      by simp only [evalOp, envLL0, env_get_ne (nodup_ne_ds hndLL (i := 5) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndLL (i := 4) (j := 2) rfl rfl (by decide))]; exact hEvOW,
      by simp only [evalOp, envLL0, env_get_ne (nodup_ne_ds hndLL (i := 5) (j := 3) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndLL (i := 4) (j := 3) rfl rfl (by decide))]; exact hEvNW,
      hblksTJ, hSteps9,
      by simp only [fr6, fr9_3, fr9_2, fr9_1, Frame.setVal, Frame.succ, h9B], rfl, rfl, rfl,
      by simp only [fr6, fr9_3, fr9_2, fr9_1, Frame.setVal, Frame.succ],
      by show fr9_3.env.size = _; rw [succ_setVal_env_size, succ_setVal_env_size]; exact h9Sz,
      by simp only [fr6, fr9_3, fr9_2, fr9_1, Frame.setVal, Frame.succ],
      by simp only [fr6, fr9_3, fr9_2, fr9_1, Frame.setVal, Frame.succ, h9BorEq],
      by show fr9_3.roots[0]? = _; exact succ_setVal_rootK_ds (h9B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h9B ▸ hroots0) hrt0Slot h91_r0),
      by show fr9_3.roots[2]? = _; exact succ_setVal_rootK_ds (h9B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h9B ▸ hroots2) hrt2Slot h91_r2),
      by show fr9_3.env[0]? = _
         rw [succ_setVal_env_ne (nodup_ne_ds hnd9 (i := 0) (j := 3) rfl rfl (by decide)),
             succ_setVal_env_ne (nodup_ne_ds hnd9 (i := 0) (j := 2) rfl rfl (by decide))]; exact h9_0,
      by show fr9_3.env[vOldW]? = _
         rw [succ_setVal_env_ne (nodup_ne_ds hnd9 (i := 1) (j := 3) rfl rfl (by decide)),
             succ_setVal_env_ne (nodup_ne_ds hnd9 (i := 1) (j := 2) rfl rfl (by decide))]; exact h9_ow⟩
  | succ rem' ih =>
    intro i s w st o env prev fr hrem hprev hEvSlot hEvSl hEvOW hEvNW hrel hobj hwr0 hwr1 hld0 hld1
      hck hcR0Lt hcR0 hcR1Lt hcR1 hcR2Lt hcSlLt hcSl
      hfrB hfrBlk hfrSt hfrW hfrPend hfrSz hfrSess hfrBor hfrR0 hfrR1 hfrR2 hfr0 hfrSpF hfrOWEx hblks
    by_cases hiLt : i < newWords
    · have hi256 : i < 2 ^ 256 := by omega
      have hi32Lt : i * 32 < 2 ^ 256 := by omega
      have hiNxt256 : i + 1 < 2 ^ 256 := by omega
      obtain ⟨boLL, hbmLL, hresLL⟩ := hblocks_step_phi1_2 (val := .int 256 i) (hrun := hblks) hbLL hbLLP (by
        rcases hprev with ⟨rfl, rfl⟩ | ⟨rfl, hnx⟩
        · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp]
        · simp only [beq_eq_false_iff_ne.mpr hbidNe.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            Option.bind_some, hnx])
      rw [hbLLB] at hbmLL
      let envLL0 : HEnv := env.insert vIdxL (.int 256 i)
      obtain ⟨envLL1, hbvLL1, hbmLL2⟩ := hbody_step_ok_ds (vals := [.int 1 1]) (st1 := st) hbmLL (by
        show stepInst S.ctx I envLL0 st _ = _
        simp only [stepInst, evalOp, envLL0, Std.TreeMap.getElem?_insert_self,
          env_get_ne (nodup_ne_ds hndLL (i := 4) (j := 3) rfl rfl (by decide)),
          show env[vNewWords]? = some (.int 256 newWords) from hEvNW,
          Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
          Fe.Sonatina.CmpOp.eval, beq_self_eq_true, hiLt, decide_true, ↓reduceIte])
      have henvLL1 := bindVals_one_eq hbvLL1; subst henvLL1
      have hboLL := hbody_nil_eq hbmLL2; subst hboLL; dsimp only at hresLL
      have hblksLB := hblocks_br_next_ds (cond := true) hbLLT
        (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, ↓reduceIte]) hresLL
      simp only [↓reduceIte] at hblksLB
      obtain ⟨boLB, hbmLB, hresLB⟩ := hblocks_step_body hbLB hbLBP hblksLB
      rw [hbLBB] at hbmLB
      let envB0 : HEnv := envLL0.insert vCL (.int 1 1)
      have hB0_slot : envB0[vSlot]? = some (.int 256 slot) := by
        simp only [envB0, envLL0, env_get_ne (nodup_ne_ds hndLL (i := 5) (j := 0) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndLL (i := 4) (j := 0) rfl rfl (by decide))]; exact hEvSlot
      have hB0_sl : envB0[vSliceObj]? = some (.ptr objBlk 0) := by
        simp only [envB0, envLL0, env_get_ne (nodup_ne_ds hndLL (i := 5) (j := 1) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndLL (i := 4) (j := 1) rfl rfl (by decide))]; exact hEvSl
      have hB0_ow : envB0[vOldWords]? = some (.int 256 (match fr.env[vOldW]? with | some (some (.int ow)) => ow.toNat | _ => 0)) := by
        simp only [envB0, envLL0, env_get_ne (nodup_ne_ds hndLL (i := 5) (j := 2) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndLL (i := 4) (j := 2) rfl rfl (by decide))]; exact hEvOW
      have hB0_nw : envB0[vNewWords]? = some (.int 256 newWords) := by
        simp only [envB0, envLL0, env_get_ne (nodup_ne_ds hndLL (i := 5) (j := 3) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndLL (i := 4) (j := 3) rfl rfl (by decide))]; exact hEvNW
      have hB0_i : envB0[vIdxL]? = some (.int 256 i) := by
        simp only [envB0, envLL0, env_get_ne (nodup_ne_ds hndLL (i := 5) (j := 4) rfl rfl (by decide)),
          Std.TreeMap.getElem?_insert_self]
      -- bLongBody[0]: vOffL = i * 32
      have hmul32 := wrap_mul_lt_ds hi32Lt
      obtain ⟨envB1, hbvB1, hbmLB1⟩ := hbody_step_ok_ds (vals := [.int 256 (i * 32)]) (st1 := st) hbmLB (by
        show stepInst S.ctx I envB0 st _ = _
        simp only [stepInst, evalOp, hB0_i, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
          Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap,
          hmul32, ↓reduceIte]; rfl)
      have henvB1 := bindVals_one_eq hbvB1; subst henvB1
      -- bLongBody[1]: vPwL = payload_word(vSliceObj, vOffL)
      let pwVal := payloadWordVal w (e.addr + baseOff) len (i * 32)
      obtain ⟨oPw, hcPw, hbmLB2⟩ := hbody_call_out_ds (vs := [.ptr objBlk 0, .int 256 (i * 32)]) hbmLB1 (by
        show [Fe.Sonatina.Operand.var vSliceObj, Fe.Sonatina.Operand.var vOffL].mapM (evalOp (envB0.insert vOffL (.int 256 (i * 32)))) = _
        simp only [List.mapM_cons, List.mapM_nil, evalOp,
          env_get_ne (nodup_ne_ds hndLB (i := 5) (j := 1) rfl rfl (by decide)), hB0_sl,
          Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
      obtain ⟨hoPw, hpwLt, hPwRet⟩ :=
        payloadWord_sound (regionLen := regionLen) (creations := creations) (I := I)
          (e := e) (objBlk := objBlk) (baseOff := baseOff) (len := len) (off := i * 32) (cSl := cSl) (rest := [])
          hpwOk hrel he hobj hwr0 hwr1 hld0 hld1 hcSl hfit hwrE hbaseOff hi32Lt hcPw
      subst hoPw
      obtain ⟨envB2, hbvB2, hbmLB3⟩ := hbmLB2
      have henvB2 := bindVals_one_eq hbvB2; subst henvB2
      -- bLongBody[2]: vLocL = Payload::locate(slot, slot, i)
      obtain ⟨oLoc, hcLoc, hbmLB4⟩ := hbody_call_out_ds (vs := [.int 256 slot, .int 256 slot, .int 256 i]) hbmLB3 (by
        show [Fe.Sonatina.Operand.var vSlot, Fe.Sonatina.Operand.var vSlot, Fe.Sonatina.Operand.var vIdxL].mapM
          (evalOp ((envB0.insert vOffL (.int 256 (i * 32))).insert vPwL (.int 256 pwVal))) = _
        simp only [List.mapM_cons, List.mapM_nil, evalOp,
          env_get_ne (nodup_ne_ds hndLB (i := 6) (j := 0) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndLB (i := 5) (j := 0) rfl rfl (by decide)), hB0_slot,
          env_get_ne (nodup_ne_ds hndLB (i := 6) (j := 4) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndLB (i := 5) (j := 4) rfl rfl (by decide)), hB0_i, pure_bind]; rfl)
      let dataSlot := fromByteArrayBigEndian (KEC (Fe.Sem.natBytes slot 32)) % 2 ^ 256
      let locSlot := (dataSlot + i) % 2 ^ 256
      have hlocSlotLt : locSlot < 2 ^ 256 := Nat.mod_lt _ (by decide)
      obtain ⟨hoLoc, _, _, _⟩ :=
        payloadLocate_sound (G := {}) (regionLen := regionLen) (creations := creations) (I := I) (s := s) (w := w) (rest := [])
          hlocOk hslot hi256 hcLoc
      subst hoLoc
      obtain ⟨envB3, hbvB3, hbmLB5⟩ := hbmLB4
      have henvB3 := bindVals_one_eq hbvB3; subst henvB3
      -- bLongBody[3]: vSlotIL = extractConst vLocL 0
      obtain ⟨envB4, hbvB4, hbmLB6⟩ := hbody_step_ok_ds (vals := [.int 256 locSlot]) (st1 := st) hbmLB5 (by
        simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, List.getElem?_cons_zero]; rfl)
      have henvB4 := bindVals_one_eq hbvB4; subst henvB4
      -- bLongBody[4]: evm_sstore vSlotIL vPwL (I.perm = true)
      let st1 : Fe.Sonatina.H.State :=
        { st with world := { st.world with accounts := storeWord I.codeOwner st.world.accounts (UInt256.ofNat locSlot) (UInt256.ofNat pwVal) } }
      obtain ⟨envB5, hbvB5, hbmLB7⟩ := hbody_step_ok_ds (vals := []) (st1 := st1) hbmLB6 (by
        have hss := stepInst_sstore_ops (c := S.ctx) (I := I) (st := st)
          (env := (((envB0.insert vOffL (.int 256 (i * 32))).insert vPwL (.int 256 pwVal)).insert vLocL (.agg [.int 256 locSlot, .int 256 0])).insert vSlotIL (.int 256 locSlot))
          (o0 := .var vSlotIL) (o1 := .var vPwL) (a := locSlot) (y := pwVal)
          (by simp only [evalOp, Std.TreeMap.getElem?_insert_self])
          (by simp only [evalOp,
                env_get_ne (nodup_ne_ds hndLB (i := 8) (j := 6) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 7) (j := 6) rfl rfl (by decide)),
                Std.TreeMap.getElem?_insert_self])
        rw [hperm] at hss; simpa only [↓reduceIte] using hss)
      have henvB5 : envB5 = (((envB0.insert vOffL (.int 256 (i * 32))).insert vPwL (.int 256 pwVal)).insert vLocL (.agg [.int 256 locSlot, .int 256 0])).insert vSlotIL (.int 256 locSlot) := by
        simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil,
          Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at hbvB5
        exact hbvB5.symm
      subst henvB5
      -- bLongBody[5]: vNextLPhi = i + 1
      have hadd1 := wrap_add_lt_ds hiNxt256
      obtain ⟨envB6, hbvB6, hbmLB8⟩ := hbody_step_ok_ds (vals := [.int 256 (i + 1)]) (st1 := st1) hbmLB7 (by
        simp only [stepInst, evalOp,
          env_get_ne (nodup_ne_ds hndLB (i := 8) (j := 4) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndLB (i := 7) (j := 4) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndLB (i := 6) (j := 4) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndLB (i := 5) (j := 4) rfl rfl (by decide)),
          hB0_i, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
          Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hadd1, ↓reduceIte]; rfl)
      have henvB6 := bindVals_one_eq hbvB6; subst henvB6
      have hboLB := hbody_nil_eq hbmLB8; subst hboLB; dsimp only at hresLB
      have hblksNext := hblocks_jump_next_ds hbLBT hresLB
      -- N side: nb7 (lt true) -> nb8 -> nb7
      have hSt7 : ∀ (k : Nat) (st_k : Statement),
          ([⟨sid7_0, .define vI7 (.load plR1_7 md7a)⟩,
            ⟨sid7_1, .define vIF7 (.forward fI7)⟩,
            ⟨sid7_2, .define vNw7 (.load plR0_7 md7b)⟩,
            ⟨sid7_3, .define vLt7 (.binary (.comp .lt) l7 r7)⟩][k]? = some st_k) →
          nb7.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss7]; exact hk
      have hSt7End : nb7.statements[4]? = none := by rw [← Array.getElem?_toList, hss7]; rfl
      have hplR1_7Eq : plR1_7 = ⟨.root 1, #[], plR1_7.ty⟩ := by cases plR1_7; simp at hplR1_7; simp [hplR1_7.1, hplR1_7.2]
      have hplR0_7Eq : plR0_7 = ⟨.root 0, #[], plR0_7.ty⟩ := by cases plR0_7; simp at hplR0_7; simp [hplR0_7.1, hplR0_7.2]
      have hN7_0 : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨(fr.setVal vI7 (.int i)).succ :: rest⟩ s w :=
        steps_load_rootK_ds
          ⟨hfrB ▸ hnf, by rw [hfrB, hfrBlk]; exact hnb7, by rw [hfrSt, ← hplR1_7Eq]; exact hSt7 0 _ rfl, hfrW⟩
          (hfrB ▸ hroots1) hfrR1 hcR1 (by rw [hfrSz]; exact hvI7Lt)
      let fr7_1 := (fr.setVal vI7 (.int i)).succ
      have hN7_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr7_1) (rest := rest) (s := s) (w := w)
        ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7,
         by show nb7.statements[fr.stmt + 1]? = _; rw [hfrSt]; exact hSt7 1 _ rfl, rfl⟩
        (by rw [hfI7V]; exact succ_setVal_env_self (fr := fr) (by rw [hfrSz]; exact hvI7Lt))
        (by rw [succ_setVal_env_size, hfrSz]; exact hvIF7Lt)
      let fr7_2 := (fr7_1.setVal vIF7 (.int i)).succ
      have hN7_2 : Steps P (specHost regionLen creations) I ⟨fr7_2 :: rest⟩ s w
          ⟨(fr7_2.setVal vNw7 (.int newWords)).succ :: rest⟩ s w :=
        steps_load_rootK_ds
          ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7,
           by show nb7.statements[fr.stmt + 1 + 1]? = _; rw [hfrSt, ← hplR0_7Eq]; exact hSt7 2 _ rfl, rfl⟩
          (hfrB ▸ hroots0) (succ_setVal_rootK_ds (hfrB ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (hfrB ▸ hroots0) hrt0Slot hfrR0))
          hcR0 (by rw [succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvNw7Lt)
      let fr7_3 := (fr7_2.setVal vNw7 (.int newWords)).succ
      have hN7_3 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr7_3) (rest := rest) (s := s) (w := w)
        ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7,
         by show nb7.statements[fr.stmt + 1 + 1 + 1]? = _; rw [hfrSt]; exact hSt7 3 _ rfl, rfl⟩
        (by rw [hl7V, succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 5) (j := 6) rfl rfl (by decide))]
            exact succ_setVal_env_self (fr := fr7_1) (by rw [succ_setVal_env_size, hfrSz]; exact hvIF7Lt))
        (by rw [hr7V]; exact succ_setVal_env_self (fr := fr7_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvNw7Lt))
        (by show isU256Val P fr.body l7.value = true; rw [hfrB, hl7V]; exact htuIF7)
        (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvLt7Lt)
      have hcmpT : Fe.Sem.IntTy.compare .lt (i : Int) (newWords : Int) = true := by
        simp [Fe.Sem.IntTy.compare]; omega
      rw [hcmpT] at hN7_3
      let fr7_4 := (fr7_3.setVal vLt7 (.bool true)).succ
      have hBr8 : StepTo P (specHost regionLen creations) I ⟨fr7_4 :: rest⟩ s w
          ⟨{ fr7_4 with block := 8, stmt := 0, work := [] } :: rest⟩ s w := by
        have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
          (fr := fr7_4) (blk := nb7) (tgtBlk := nb8) (cnd := cnd7) (tT := t8) (tF := t9) (cond := true)
          (rest := rest) (s := s) (w := w)
          (hfrB ▸ hnf) (by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7)
          (by show nb7.statements[fr.stmt + 1 + 1 + 1 + 1]? = none; rw [hfrSt]; exact hSt7End) rfl htm7
          (by rw [hcnd7V]; exact succ_setVal_env_self (fr := fr7_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvLt7Lt))
          (by show fr.body.blocks[t8.block]? = some nb8; rw [hfrB, ht8B]; exact hnb8) hp8 ht8A
        simpa [ht8B] using h
      let fr8_0_raw : Frame := { fr7_4 with block := 8, stmt := 0, work := [] }
      obtain ⟨fr8_0, hfr8_0Eq, h8F, h8B, h8Blk, h8St, h8W, h8Pend, h8Rts, h8Sz, h8Env, h8Sess, h8Bor, _⟩ :=
        frame_seal_ds (fr := fr8_0_raw) (f := fr.func) (b := b) (blk := 8) (st := 0) (rs := fr8_0_raw.roots) (n := b.values.size)
          rfl hfrB rfl rfl rfl hfrPend rfl
          (by simp only [fr8_0_raw, fr7_4, fr7_3, fr7_2, fr7_1, succ_setVal_env_size, hfrSz])
      have h8_r0 : fr8_0.roots[0]? = some (some (.cell cR0 [])) := by
        rw [h8Rts]; show fr7_4.roots[0]? = _
        exact succ_setVal_rootK_ds (hfrB ▸ hroots0) hrt0Slot
          (succ_setVal_rootK_ds (hfrB ▸ hroots0) hrt0Slot
            (succ_setVal_rootK_ds (hfrB ▸ hroots0) hrt0Slot
              (succ_setVal_rootK_ds (hfrB ▸ hroots0) hrt0Slot hfrR0)))
      have h8_r1 : fr8_0.roots[1]? = some (some (.cell cR1 [])) := by
        rw [h8Rts]; show fr7_4.roots[1]? = _
        exact succ_setVal_rootK_ds (hfrB ▸ hroots1) hrt1Slot
          (succ_setVal_rootK_ds (hfrB ▸ hroots1) hrt1Slot
            (succ_setVal_rootK_ds (hfrB ▸ hroots1) hrt1Slot
              (succ_setVal_rootK_ds (hfrB ▸ hroots1) hrt1Slot hfrR1)))
      have h8_r2 : fr8_0.roots[2]? = some (some (.cell cR2 [])) := by
        rw [h8Rts]; show fr7_4.roots[2]? = _
        exact succ_setVal_rootK_ds (hfrB ▸ hroots2) hrt2Slot
          (succ_setVal_rootK_ds (hfrB ▸ hroots2) hrt2Slot
            (succ_setVal_rootK_ds (hfrB ▸ hroots2) hrt2Slot
              (succ_setVal_rootK_ds (hfrB ▸ hroots2) hrt2Slot hfrR2)))
      have h8_0 : fr8_0.env[0]? = some (some (.ref (.host .storage slot none))) := by
        rw [h8Env, succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 0) (j := 7) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 0) (j := 6) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 0) (j := 5) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 0) (j := 4) rfl rfl (by decide))]; exact hfr0
      have h8_spF : fr8_0.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
        rw [h8Env, succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 2) (j := 7) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 2) (j := 6) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 2) (j := 5) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 2) (j := 4) rfl rfl (by decide))]; exact hfrSpF
      have h8_ow : fr8_0.env[vOldW]? = fr.env[vOldW]? := by
        rw [h8Env, succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 3) (j := 7) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 3) (j := 6) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 3) (j := 5) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd7 (i := 3) (j := 4) rfl rfl (by decide))]
      have hSt8 : ∀ (k : Nat) (st_k : Statement),
          ([⟨sid8_0, .define vI0_8 (.load plR1a_8 md8a)⟩,
            ⟨sid8_1, .define vIF0_8 (.forward fI0_8)⟩,
            ⟨sid8_2, .define v32_8 (.const c32_8)⟩,
            ⟨sid8_3, .define vOff_8 (.binary (.mul .wrapping) l8_1 r8_1)⟩,
            ⟨sid8_4, .define vMS_8 (.makeView plSp_8 .read)⟩,
            ⟨sid8_5, .define vPw_8 (.call csPw_8 pwN aPw_8 ePw_8)⟩,
            ⟨sid8_6, .define vKey_8 (.load plR1b_8 md8b)⟩,
            ⟨sid8_7, .store plEnt_8 svPw_8⟩,
            ⟨sid8_8, .define vU0_8 (.const cu0_8)⟩,
            ⟨sid8_9, .define v1_8 (.const c1_8)⟩,
            ⟨sid8_10, .define vI1_8 (.load plR1c_8 md8c)⟩,
            ⟨sid8_11, .define vNxt_8 (.binary (.add .wrapping) l8_2 r8_2)⟩,
            ⟨sid8_12, .define vNxtF_8 (.forward fNxt_8)⟩,
            ⟨sid8_13, .store plR1d_8 svNxt_8⟩,
            ⟨sid8_14, .define vU1_8 (.const cu1_8)⟩][k]? = some st_k) →
          nb8.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss8]; exact hk
      have hSt8End : nb8.statements[15]? = none := by rw [← Array.getElem?_toList, hss8]; rfl
      have hplR1aEq : plR1a_8 = ⟨.root 1, #[], plR1a_8.ty⟩ := by cases plR1a_8; simp at hplR1a_8; simp [hplR1a_8.1, hplR1a_8.2]
      have hplR1bEq : plR1b_8 = ⟨.root 1, #[], plR1b_8.ty⟩ := by cases plR1b_8; simp at hplR1b_8; simp [hplR1b_8.1, hplR1b_8.2]
      have hplR1cEq : plR1c_8 = ⟨.root 1, #[], plR1c_8.ty⟩ := by cases plR1c_8; simp at hplR1c_8; simp [hplR1c_8.1, hplR1c_8.2]
      have hplR1dEq : plR1d_8 = ⟨.root 1, #[], plR1d_8.ty⟩ := by cases plR1d_8; simp at hplR1d_8; simp [hplR1d_8.1, hplR1d_8.2]
      have hplSpEq : plSp_8 = ⟨.capabilityTarget vSpF, #[], plSp_8.ty⟩ := by cases plSp_8; simp at hplSp_8; simp [hplSp_8.1, hplSp_8.2]
      -- nb8[0..4]
      have hN8_0 : Steps P (specHost regionLen creations) I ⟨fr8_0 :: rest⟩ s w ⟨(fr8_0.setVal vI0_8 (.int i)).succ :: rest⟩ s w :=
        steps_load_rootK_ds
          ⟨h8B ▸ hnf, by rw [h8B, h8Blk]; exact hnb8, by rw [h8St, ← hplR1aEq]; exact hSt8 0 _ rfl, h8W⟩
          (h8B ▸ hroots1) h8_r1 hcR1 (by rw [h8Sz]; exact hvI08Lt)
      let fr8_1 := (fr8_0.setVal vI0_8 (.int i)).succ
      have hN8_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr8_1) (rest := rest) (s := s) (w := w)
        ⟨h8B ▸ hnf, by show fr8_0.body.blocks[fr8_0.block]? = _; rw [h8B, h8Blk]; exact hnb8,
         by show nb8.statements[fr8_0.stmt + 1]? = _; rw [h8St]; exact hSt8 1 _ rfl, rfl⟩
        (by rw [hfI08V]; exact succ_setVal_env_self (fr := fr8_0) (by rw [h8Sz]; exact hvI08Lt))
        (by rw [succ_setVal_env_size, h8Sz]; exact hvIF08Lt)
      let fr8_2 := (fr8_1.setVal vIF0_8 (.int i)).succ
      have hN8_2 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr8_2) (rest := rest) (s := s) (w := w)
        ⟨h8B ▸ hnf, by show fr8_0.body.blocks[fr8_0.block]? = _; rw [h8B, h8Blk]; exact hnb8,
         by show nb8.statements[fr8_0.stmt + 1 + 1]? = _; rw [h8St]; exact hSt8 2 _ rfl, rfl⟩
        hc32_8 (by decide) (by rw [succ_setVal_env_size, succ_setVal_env_size, h8Sz]; exact hv328Lt)
      let fr8_3 := (fr8_2.setVal v32_8 (.int 32)).succ
      have hN8_3 := step_define_u256_mulWrap_le_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr8_3) (rest := rest) (s := s) (w := w)
        ⟨h8B ▸ hnf, by show fr8_0.body.blocks[fr8_0.block]? = _; rw [h8B, h8Blk]; exact hnb8,
         by show nb8.statements[fr8_0.stmt + 1 + 1 + 1]? = _; rw [h8St]; exact hSt8 3 _ rfl, rfl⟩
        (by rw [hl81V, succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 5) (j := 6) rfl rfl (by decide))]
            exact succ_setVal_env_self (fr := fr8_1) (by rw [succ_setVal_env_size, h8Sz]; exact hvIF08Lt))
        (by rw [hr81V]; exact succ_setVal_env_self (fr := fr8_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h8Sz]; exact hv328Lt))
        (by show isU256Val P fr8_0.body l8_1.value = true; rw [h8B, hl81V]; exact htuIF08)
        hi32Lt (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h8Sz]; exact hvOff8Lt)
      let fr8_4 := (fr8_3.setVal vOff_8 (.int ((i * 32 : Nat) : Int))).succ
      obtain ⟨viSp, tiSp, ckSp, stySp, hviSp, htiSp, htkSp⟩ := hasCapTargetDS_spec hcapSpF
      have hN8_4 : Steps P (specHost regionLen creations) I ⟨fr8_4 :: rest⟩ s w
          ⟨(fr8_4.setVal vMS_8 (.ref (.cell cSl []))).succ :: rest⟩ s w :=
        steps_makeView_capTarget
          ⟨h8B ▸ hnf, by show fr8_0.body.blocks[fr8_0.block]? = _; rw [h8B, h8Blk]; exact hnb8,
           by show nb8.statements[fr8_0.stmt + 1 + 1 + 1 + 1]? = _; rw [h8St, ← hplSpEq]; exact hSt8 4 _ rfl, rfl⟩
          (by show fr8_0.body.values[vSpF]? = _; rw [h8B]; exact hviSp) htiSp htkSp
          (by rw [succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 7) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 6) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 5) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 4) rfl rfl (by decide))]; exact h8_spF)
          (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h8Sz]; exact hvMS8Lt)
      let fr8_5_raw := (fr8_4.setVal vMS_8 (.ref (.cell cSl []))).succ
      obtain ⟨fr8_5, hfr8_5Eq, h85F, h85B, h85Blk, h85St, h85W, h85Pend, h85Rts, h85Sz, h85Env, h85Sess, h85Bor, _⟩ :=
        frame_seal_ds (fr := fr8_5_raw) (f := fr.func) (b := b) (blk := 8) (st := 5) (rs := fr8_5_raw.roots) (n := b.values.size)
          h8F h8B h8Blk (by simp [fr8_5_raw, fr8_4, fr8_3, fr8_2, fr8_1, Frame.succ, Frame.setVal, h8St])
          rfl h8Pend rfl (by simp [fr8_5_raw, fr8_4, fr8_3, fr8_2, fr8_1, Frame.succ, Frame.setVal, h8Sz])
      have h85_r0 : fr8_5.roots[0]? = some (some (.cell cR0 [])) := by
        rw [h85Rts]
        exact succ_setVal_rootK_ds (h8B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h8B ▸ hroots0) hrt0Slot
          (succ_setVal_rootK_ds (h8B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h8B ▸ hroots0) hrt0Slot
            (succ_setVal_rootK_ds (h8B ▸ hroots0) hrt0Slot h8_r0))))
      have h85_r1 : fr8_5.roots[1]? = some (some (.cell cR1 [])) := by
        rw [h85Rts]
        exact succ_setVal_rootK_ds (h8B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h8B ▸ hroots1) hrt1Slot
          (succ_setVal_rootK_ds (h8B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h8B ▸ hroots1) hrt1Slot
            (succ_setVal_rootK_ds (h8B ▸ hroots1) hrt1Slot h8_r1))))
      have h85_r2 : fr8_5.roots[2]? = some (some (.cell cR2 [])) := by
        rw [h85Rts]
        exact succ_setVal_rootK_ds (h8B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h8B ▸ hroots2) hrt2Slot
          (succ_setVal_rootK_ds (h8B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h8B ▸ hroots2) hrt2Slot
            (succ_setVal_rootK_ds (h8B ▸ hroots2) hrt2Slot h8_r2))))
      have h85_0 : fr8_5.env[0]? = some (some (.ref (.host .storage slot none))) := by
        rw [h85Env, succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 8) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 7) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 6) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 5) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 4) rfl rfl (by decide))]; exact h8_0
      have h85_spF : fr8_5.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
        rw [h85Env, succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 8) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 7) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 6) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 5) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 4) rfl rfl (by decide))]; exact h8_spF
      have h85_ow : fr8_5.env[vOldW]? = fr.env[vOldW]? := by
        rw [h85Env, succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 8) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 7) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 6) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 5) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 4) rfl rfl (by decide))]; exact h8_ow
      have h85_off : fr8_5.env[vOff_8]? = some (some (.int ((i * 32 : Nat) : Int))) := by
        rw [h85Env, succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 7) (j := 8) rfl rfl (by decide))]
        exact succ_setVal_env_self (fr := fr8_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h8Sz]; exact hvOff8Lt)
      have h85_ms : fr8_5.env[vMS_8]? = some (some (.ref (.cell cSl []))) := by
        rw [h85Env]; exact succ_setVal_env_self (fr := fr8_4)
          (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h8Sz]; exact hvMS8Lt)
      -- nb8[5..9]
      obtain ⟨hePw8, hmaPw8⟩ := mapM_args_2_ds (fr := fr8_5) haPw8 h85_ms h85_off
      subst hePw8
      have hpwBody : (bodyOf P pwN).isSome = true := by
        unfold payloadWordOk at hpwOk; split at hpwOk; swap; · cases hpwOk
        rename_i hbPw; simp [hbPw]
      have hPwRet' := (payloadWord_sound (regionLen := regionLen) (creations := creations) (I := I)
        (e := e) (objBlk := objBlk) (baseOff := baseOff) (len := len) (off := i * 32) (cSl := cSl)
        (rest := { fr8_5 with work := [], pending := some ⟨.define vPw_8, #[]⟩ } :: rest)
        hpwOk hrel he hobj hwr0 hwr1 hld0 hld1 hcSl hfit hwrE hbaseOff hi32Lt hcPw).2.2
      have hN8_5 : Steps P (specHost regionLen creations) I ⟨fr8_5 :: rest⟩ s w
          ⟨(fr8_5.setVal vPw_8 (.int pwVal)).succ :: rest⟩ s w :=
        steps_call_body_define
          ⟨h85B ▸ hnf, by rw [h85B, h85Blk]; exact hnb8, by rw [h85St]; exact hSt8 5 _ rfl, h85W⟩
          hmaPw8 hpwBody (by rw [h85Sz]; exact hvPw8Lt) h85Pend hPwRet'
      let fr8_6 := (fr8_5.setVal vPw_8 (.int pwVal)).succ
      have hN8_6 : Steps P (specHost regionLen creations) I ⟨fr8_6 :: rest⟩ s w
          ⟨(fr8_6.setVal vKey_8 (.int i)).succ :: rest⟩ s w :=
        steps_load_rootK_ds
          ⟨h85B ▸ hnf, by show fr8_5.body.blocks[fr8_5.block]? = _; rw [h85B, h85Blk]; exact hnb8,
           by show nb8.statements[fr8_5.stmt + 1]? = _; rw [h85St, ← hplR1bEq]; exact hSt8 6 _ rfl, rfl⟩
          (h85B ▸ hroots1) (succ_setVal_rootK_ds (h85B ▸ hroots1) hrt1Slot h85_r1) hcR1
          (by rw [succ_setVal_env_size, h85Sz]; exact hvKey8Lt)
      let fr8_7 := (fr8_6.setVal vKey_8 (.int i)).succ
      have hlocBody : (bodyOf P entry0.locate).isSome = true := by
        unfold payloadLocateOk at hlocOk; split at hlocOk; swap; · cases hlocOk
        rename_i hbLoc; simp [hbLoc]
      let w1 : World := stored I w locSlot pwVal
      obtain ⟨_, sLoc, hckLoc, hLocRet⟩ :=
        payloadLocate_sound (G := {}) (regionLen := regionLen) (creations := creations) (I := I)
          (s := s) (w := w)
          (rest := { fr8_7 with work := [.located entry0 .storage [] (.store plEnt_8.ty (.int pwVal))], pending := some ⟨.item, #[]⟩ } :: rest)
          hlocOk hslot hi256 hcLoc
      have hN8_7 : Steps P (specHost regionLen creations) I ⟨fr8_7 :: rest⟩ s w
          ⟨fr8_7.succ :: rest⟩ sLoc w1 :=
        steps_store_solStringEntry_at (h85B ▸ info)
          ⟨h85B ▸ hnf, by show fr8_5.body.blocks[fr8_5.block]? = _; rw [h85B, h85Blk]; exact hnb8,
           by show nb8.statements[fr8_5.stmt + 1 + 1]? = _; rw [h85St]; exact hSt8 7 _ rfl, rfl⟩
          h85Pend hplEnt8B hplEnt8P hplEnt8Ty (by show fr8_5.body.entries.find? _ = _; rw [h85B]; exact hent)
          hspE hcod hpinE
          (by rw [succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 10) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 9) rfl rfl (by decide))]; exact h85_0)
          hslot (succ_setVal_env_self (fr := fr8_6) (by rw [succ_setVal_env_size, h85Sz]; exact hvKey8Lt))
          (by rw [hsvPw8V, succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 9) (j := 10) rfl rfl (by decide))]
              exact succ_setVal_env_self (fr := fr8_5) (by rw [h85Sz]; exact hvPw8Lt))
          hpwLt hperm hlocBody hLocRet
      have hrelLoc : StRel G sLoc w st := hrel.keepCells hckLoc
      have hrel1 : StRel G sLoc w1 st1 := stRel_sstore_ds hrelLoc
      have hckLoc0 : CellsKeep n0 s0 sLoc G G :=
        cellsKeep_trans_empty_ds hck hckLoc (Nat.le_trans hn0CR1 (Nat.le_of_lt hcR1Lt))
      have hcR0LtLoc : cR0 < sLoc.cells.size := Nat.lt_of_lt_of_le hcR0Lt hckLoc.1
      have hcR1LtLoc : cR1 < sLoc.cells.size := Nat.lt_of_lt_of_le hcR1Lt hckLoc.1
      have hcR2LtLoc : cR2 < sLoc.cells.size := Nat.lt_of_lt_of_le hcR2Lt hckLoc.1
      have hcSlLtLoc : cSl < sLoc.cells.size := Nat.lt_of_lt_of_le hcSlLt hckLoc.1
      have hcR0Loc : sLoc.cells[cR0]? = some (some (.int newWords)) :=
        (hckLoc.2.1 cR0 hcR0Lt (.inr fun ⟨_, hm, _⟩ => nomatch hm)).trans hcR0
      have hcR1Loc : sLoc.cells[cR1]? = some (some (.int i)) :=
        (hckLoc.2.1 cR1 hcR1Lt (.inr fun ⟨_, hm, _⟩ => nomatch hm)).trans hcR1
      have hcSlLoc : sLoc.cells[cSl]? = some (some (.agg #[.ptr (e.addr + baseOff), .int len])) :=
        (hckLoc.2.1 cSl hcSlLt (.inr fun ⟨_, hm, _⟩ => nomatch hm)).trans hcSl
      let fr8_8 := fr8_7.succ
      have hN8_8 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr8_8) (rest := rest) (s := sLoc) (w := w1)
        ⟨h85B ▸ hnf, by show fr8_5.body.blocks[fr8_5.block]? = _; rw [h85B, h85Blk]; exact hnb8,
         by show nb8.statements[fr8_5.stmt + 1 + 1 + 1]? = _; rw [h85St]; exact hSt8 8 _ rfl, rfl⟩
        hcu0_8 (by rw [show fr8_8.env.size = fr8_7.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, h85Sz]; exact hvU08Lt)
      let fr8_9 := (fr8_8.setVal vU0_8 unitValue).succ
      have hN8_9 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr8_9) (rest := rest) (s := sLoc) (w := w1)
        ⟨h85B ▸ hnf, by show fr8_5.body.blocks[fr8_5.block]? = _; rw [h85B, h85Blk]; exact hnb8,
         by show nb8.statements[fr8_5.stmt + 1 + 1 + 1 + 1]? = _; rw [h85St]; exact hSt8 9 _ rfl, rfl⟩
        hc1_8 (by decide) (by rw [succ_setVal_env_size, show fr8_8.env.size = fr8_7.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, h85Sz]; exact hv18Lt)
      let fr8_10_raw := (fr8_9.setVal v1_8 (.int 1)).succ
      obtain ⟨fr8_10, hfr8_10Eq, _, h810B, h810Blk, h810St, h810W, h810Pend, h810Rts, h810Sz, h810Env, h810Sess, h810Bor, _⟩ :=
        frame_seal_ds (fr := fr8_10_raw) (f := fr.func) (b := b) (blk := 8) (st := 10) (rs := fr8_10_raw.roots) (n := b.values.size)
          h85F h85B h85Blk (by simp [fr8_10_raw, fr8_9, fr8_8, fr8_7, fr8_6, Frame.succ, Frame.setVal, h85St])
          rfl h85Pend rfl (by simp [fr8_10_raw, fr8_9, fr8_8, fr8_7, fr8_6, Frame.succ, Frame.setVal, h85Sz])
      have h810_r0 : fr8_10.roots[0]? = some (some (.cell cR0 [])) := by
        rw [h810Rts]
        have h1 : fr8_7.roots[0]? = some (some (.cell cR0 [])) :=
          succ_setVal_rootK_ds (h85B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h85B ▸ hroots0) hrt0Slot h85_r0)
        have h2 : fr8_8.roots[0]? = some (some (.cell cR0 [])) := h1
        exact succ_setVal_rootK_ds (h85B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h85B ▸ hroots0) hrt0Slot h2)
      have h810_r1 : fr8_10.roots[1]? = some (some (.cell cR1 [])) := by
        rw [h810Rts]
        have h1 : fr8_7.roots[1]? = some (some (.cell cR1 [])) :=
          succ_setVal_rootK_ds (h85B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h85B ▸ hroots1) hrt1Slot h85_r1)
        have h2 : fr8_8.roots[1]? = some (some (.cell cR1 [])) := h1
        exact succ_setVal_rootK_ds (h85B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h85B ▸ hroots1) hrt1Slot h2)
      have h810_r2 : fr8_10.roots[2]? = some (some (.cell cR2 [])) := by
        rw [h810Rts]
        have h1 : fr8_7.roots[2]? = some (some (.cell cR2 [])) :=
          succ_setVal_rootK_ds (h85B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h85B ▸ hroots2) hrt2Slot h85_r2)
        have h2 : fr8_8.roots[2]? = some (some (.cell cR2 [])) := h1
        exact succ_setVal_rootK_ds (h85B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h85B ▸ hroots2) hrt2Slot h2)
      have h810_0 : fr8_10.env[0]? = some (some (.ref (.host .storage slot none))) := by
        rw [h810Env, succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 12) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 11) rfl rfl (by decide)),
          show fr8_8.env = fr8_7.env from rfl,
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 10) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 9) rfl rfl (by decide))]; exact h85_0
      have h810_spF : fr8_10.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
        rw [h810Env, succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 12) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 11) rfl rfl (by decide)),
          show fr8_8.env = fr8_7.env from rfl,
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 10) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 9) rfl rfl (by decide))]; exact h85_spF
      have h810_ow : fr8_10.env[vOldW]? = fr.env[vOldW]? := by
        rw [h810Env, succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 12) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 11) rfl rfl (by decide)),
          show fr8_8.env = fr8_7.env from rfl,
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 10) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 9) rfl rfl (by decide))]; exact h85_ow
      have h810_1 : fr8_10.env[v1_8]? = some (some (.int 1)) := by
        rw [h810Env]; exact succ_setVal_env_self (fr := fr8_9)
          (by rw [succ_setVal_env_size, show fr8_8.env.size = fr8_7.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, h85Sz]; exact hv18Lt)
      -- nb8[10..14] -> goto 7
      have hN8_10 : Steps P (specHost regionLen creations) I ⟨fr8_10 :: rest⟩ sLoc w1
          ⟨(fr8_10.setVal vI1_8 (.int i)).succ :: rest⟩ sLoc w1 :=
        steps_load_rootK_ds
          ⟨h810B ▸ hnf, by rw [h810B, h810Blk]; exact hnb8, by rw [h810St, ← hplR1cEq]; exact hSt8 10 _ rfl, h810W⟩
          (h810B ▸ hroots1) h810_r1 hcR1Loc (by rw [h810Sz]; exact hvI18Lt)
      let fr8_11 := (fr8_10.setVal vI1_8 (.int i)).succ
      have hN8_11 := step_define_u256_addWrap_le_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr8_11) (rest := rest) (s := sLoc) (w := w1)
        ⟨h810B ▸ hnf, by show fr8_10.body.blocks[fr8_10.block]? = _; rw [h810B, h810Blk]; exact hnb8,
         by show nb8.statements[fr8_10.stmt + 1]? = _; rw [h810St]; exact hSt8 11 _ rfl, rfl⟩
        (by rw [hl82V]; exact succ_setVal_env_self (fr := fr8_10) (by rw [h810Sz]; exact hvI18Lt)) (by rw [hr82V, succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 12) (j := 13) rfl rfl (by decide))]; exact h810_1)
        (by show isU256Val P fr8_10.body l8_2.value = true; rw [h810B, hl82V]; exact htuI18)
        hiNxt256 (by rw [succ_setVal_env_size, h810Sz]; exact hvNxt8Lt)
      let fr8_12 := (fr8_11.setVal vNxt_8 (.int ((i + 1 : Nat) : Int))).succ
      have hN8_12 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr8_12) (rest := rest) (s := sLoc) (w := w1)
        ⟨h810B ▸ hnf, by show fr8_10.body.blocks[fr8_10.block]? = _; rw [h810B, h810Blk]; exact hnb8,
         by show nb8.statements[fr8_10.stmt + 1 + 1]? = _; rw [h810St]; exact hSt8 12 _ rfl, rfl⟩
        (by rw [hfNxt8V]; exact succ_setVal_env_self (fr := fr8_11) (by rw [succ_setVal_env_size, h810Sz]; exact hvNxt8Lt))
        (by rw [succ_setVal_env_size, succ_setVal_env_size, h810Sz]; exact hvNxtF8Lt)
      let fr8_13 := (fr8_12.setVal vNxtF_8 (.int ((i + 1 : Nat) : Int))).succ
      let sNext : InterpState := { sLoc with cells := sLoc.cells.set! cR1 (some (.int (i + 1))) }
      have hN8_13 : Steps P (specHost regionLen creations) I ⟨fr8_13 :: rest⟩ sLoc w1
          ⟨fr8_13.succ :: rest⟩ sNext w1 :=
        steps_store_rootK_ds
          ⟨h810B ▸ hnf, by show fr8_10.body.blocks[fr8_10.block]? = _; rw [h810B, h810Blk]; exact hnb8,
           by show nb8.statements[fr8_10.stmt + 1 + 1 + 1]? = _; rw [h810St, ← hplR1dEq]; exact hSt8 13 _ rfl, rfl⟩
          (h810B ▸ hroots1) (succ_setVal_rootK_ds (h810B ▸ hroots1) hrt1Slot
            (succ_setVal_rootK_ds (h810B ▸ hroots1) hrt1Slot
              (succ_setVal_rootK_ds (h810B ▸ hroots1) hrt1Slot h810_r1)))
          (by rw [hsvNxt8V]; exact succ_setVal_env_self (fr := fr8_12) (by rw [succ_setVal_env_size, succ_setVal_env_size, h810Sz]; exact hvNxtF8Lt))
          hcR1LtLoc
      let fr8_14 := fr8_13.succ
      have hN8_14 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr8_14) (rest := rest) (s := sNext) (w := w1)
        ⟨h810B ▸ hnf, by show fr8_10.body.blocks[fr8_10.block]? = _; rw [h810B, h810Blk]; exact hnb8,
         by show nb8.statements[fr8_10.stmt + 1 + 1 + 1 + 1]? = _; rw [h810St]; exact hSt8 14 _ rfl, rfl⟩
        hcu1_8 (by rw [show fr8_14.env.size = fr8_13.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h810Sz]; exact hvU18Lt)
      let fr8_15 := (fr8_14.setVal vU1_8 unitValue).succ
      have hG7 : StepTo P (specHost regionLen creations) I ⟨fr8_15 :: rest⟩ sNext w1
          ⟨{ fr8_15 with block := 7, stmt := 0, work := [] } :: rest⟩ sNext w1 := by
        have h := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
          (fr := fr8_15) (blk := nb8) (tgtBlk := nb7) (tgt := t7_8)
          (rest := rest) (s := sNext) (w := w1)
          (h810B ▸ hnf) (by show fr8_10.body.blocks[fr8_10.block]? = _; rw [h810B, h810Blk]; exact hnb8)
          (by show nb8.statements[fr8_10.stmt + 1 + 1 + 1 + 1 + 1]? = none; rw [h810St]; exact hSt8End) rfl htm8
          (by show fr8_10.body.blocks[t7_8.block]? = some nb7; rw [h810B, ht78B]; exact hnb7) hp7 ht78A
        simpa [ht78B] using h
      let frNext : Frame := { fr8_15 with block := 7, stmt := 0, work := [] }
      have hrelNext : StRel G sNext w1 st1 := stRel_setCell_fresh_ds hrel1 hn0CR1 hobjN0
      have hckNext : CellsKeep n0 s0 sNext G G :=
        cellsKeep_setCell_fresh_ds hckLoc0 hn0CR1 hcR1LtLoc hobjN0
      have hcR0LtNext : cR0 < sNext.cells.size := by simpa [sNext, Array.size_set!] using hcR0LtLoc
      have hcR1LtNext : cR1 < sNext.cells.size := by simpa [sNext, Array.size_set!] using hcR1LtLoc
      have hcR2LtNext : cR2 < sNext.cells.size := by simpa [sNext, Array.size_set!] using hcR2LtLoc
      have hcSlLtNext : cSl < sNext.cells.size := by simpa [sNext, Array.size_set!] using hcSlLtLoc
      have hcR0Next : sNext.cells[cR0]? = some (some (.int newWords)) := by
        simp [sNext, hcR0Ne1.symm, hcR0Loc]
      have hcR1Next : sNext.cells[cR1]? = some (some (.int (i + 1))) := by
        simp [sNext, hcR1LtLoc]
      have hcSlNext : sNext.cells[cSl]? = some (some (.agg #[.ptr (e.addr + baseOff), .int len])) := by
        simp [sNext, hcSlNe1.symm, hcSlLoc]
      have hNext_ow : frNext.env[vOldW]? = fr.env[vOldW]? := by
        show fr8_15.env[vOldW]? = _
        rw [succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 16) rfl rfl (by decide)),
          show fr8_14.env = fr8_13.env from rfl,
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 15) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 14) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 3) (j := 13) rfl rfl (by decide))]; exact h810_ow
      have hNext_0 : frNext.env[0]? = some (some (.ref (.host .storage slot none))) := by
        show fr8_15.env[0]? = _
        rw [succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 16) rfl rfl (by decide)),
          show fr8_14.env = fr8_13.env from rfl,
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 15) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 14) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 0) (j := 13) rfl rfl (by decide))]; exact h810_0
      have hNext_spF : frNext.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
        show fr8_15.env[vSpF]? = _
        rw [succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 16) rfl rfl (by decide)),
          show fr8_14.env = fr8_13.env from rfl,
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 15) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 14) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd8 (i := 2) (j := 13) rfl rfl (by decide))]; exact h810_spF
      have hNext_r0 : frNext.roots[0]? = some (some (.cell cR0 [])) := by
        show fr8_15.roots[0]? = _
        have h1 : fr8_13.roots[0]? = some (some (.cell cR0 [])) :=
          succ_setVal_rootK_ds (h810B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h810B ▸ hroots0) hrt0Slot
            (succ_setVal_rootK_ds (h810B ▸ hroots0) hrt0Slot h810_r0))
        have h2 : fr8_14.roots[0]? = some (some (.cell cR0 [])) := h1
        exact succ_setVal_rootK_ds (h810B ▸ hroots0) hrt0Slot h2
      have hNext_r1 : frNext.roots[1]? = some (some (.cell cR1 [])) := by
        show fr8_15.roots[1]? = _
        have h1 : fr8_13.roots[1]? = some (some (.cell cR1 [])) :=
          succ_setVal_rootK_ds (h810B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h810B ▸ hroots1) hrt1Slot
            (succ_setVal_rootK_ds (h810B ▸ hroots1) hrt1Slot h810_r1))
        have h2 : fr8_14.roots[1]? = some (some (.cell cR1 [])) := h1
        exact succ_setVal_rootK_ds (h810B ▸ hroots1) hrt1Slot h2
      have hNext_r2 : frNext.roots[2]? = some (some (.cell cR2 [])) := by
        show fr8_15.roots[2]? = _
        have h1 : fr8_13.roots[2]? = some (some (.cell cR2 [])) :=
          succ_setVal_rootK_ds (h810B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h810B ▸ hroots2) hrt2Slot
            (succ_setVal_rootK_ds (h810B ▸ hroots2) hrt2Slot h810_r2))
        have h2 : fr8_14.roots[2]? = some (some (.cell cR2 [])) := h1
        exact succ_setVal_rootK_ds (h810B ▸ hroots2) hrt2Slot h2
      have hStepsIter : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨frNext :: rest⟩ sNext w1 := by
        have hA : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr8_0 :: rest⟩ s w := by
          rw [← hfr8_0Eq]; exact hN7_0.trans (.step hN7_1 (hN7_2.trans (.step hN7_3 (.single hBr8))))
        have hB : Steps P (specHost regionLen creations) I ⟨fr8_0 :: rest⟩ s w ⟨fr8_5 :: rest⟩ s w := by
          rw [← hfr8_5Eq]; exact hN8_0.trans (.step hN8_1 (.step hN8_2 (.step hN8_3 hN8_4)))
        have hC : Steps P (specHost regionLen creations) I ⟨fr8_5 :: rest⟩ s w ⟨fr8_10 :: rest⟩ sLoc w1 := by
          rw [← hfr8_10Eq]; exact hN8_5.trans (hN8_6.trans (hN8_7.trans (.step hN8_8 (.single hN8_9))))
        have hD : Steps P (specHost regionLen creations) I ⟨fr8_10 :: rest⟩ sLoc w1 ⟨frNext :: rest⟩ sNext w1 :=
          hN8_10.trans (.step hN8_11 (.step hN8_12 (hN8_13.trans (.step hN8_14 (.single hG7)))))
        exact hA.trans (hB.trans (hC.trans hD))
      let envNext : HEnv :=
        ((((envB0.insert vOffL (.int 256 (i * 32))).insert vPwL (.int 256 pwVal)).insert vLocL (.agg [.int 256 locSlot, .int 256 0])).insert vSlotIL (.int 256 locSlot)).insert vNextLPhi (.int 256 (i + 1))
      obtain ⟨s', w', st', env', fr6, hrel', hck', hcR0Lt', hcR0', hcR2Lt',
        hEvSlot', hEvOW', hEvNW', hblksTJ, hStepsRest,
        h6B, h6Blk, h6St, h6W, h6Pend, h6Sz, h6Sess, h6Bor, h6R0, h6R2, h6_0, h6_ow⟩ :=
        ih (i + 1) sNext w1 st1 o envNext bidLongBody frNext (by omega)
          (.inr ⟨rfl, by simp only [envNext, evalOp, Std.TreeMap.getElem?_insert_self]⟩)
          (by simp only [envNext, evalOp,
                env_get_ne (nodup_ne_ds hndLB (i := 9) (j := 0) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 8) (j := 0) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 7) (j := 0) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 6) (j := 0) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 5) (j := 0) rfl rfl (by decide))]; exact hB0_slot)
          (by simp only [envNext, evalOp,
                env_get_ne (nodup_ne_ds hndLB (i := 9) (j := 1) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 8) (j := 1) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 7) (j := 1) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 6) (j := 1) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 5) (j := 1) rfl rfl (by decide))]; exact hB0_sl)
          (by rw [hNext_ow]; simp only [envNext, evalOp,
                env_get_ne (nodup_ne_ds hndLB (i := 9) (j := 2) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 8) (j := 2) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 7) (j := 2) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 6) (j := 2) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 5) (j := 2) rfl rfl (by decide))]; exact hB0_ow)
          (by simp only [envNext, evalOp,
                env_get_ne (nodup_ne_ds hndLB (i := 9) (j := 3) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 8) (j := 3) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 7) (j := 3) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 6) (j := 3) rfl rfl (by decide)),
                env_get_ne (nodup_ne_ds hndLB (i := 5) (j := 3) rfl rfl (by decide))]; exact hB0_nw)
          hrelNext hobj hwr0 hwr1 hld0 hld1 hckNext
          hcR0LtNext hcR0Next hcR1LtNext hcR1Next hcR2LtNext hcSlLtNext hcSlNext
          (by simp only [frNext, fr8_15, fr8_14, fr8_13, fr8_12, fr8_11, Frame.setVal, Frame.succ, h810B])
          rfl rfl rfl
          (by simp only [frNext, fr8_15, fr8_14, fr8_13, fr8_12, fr8_11, Frame.setVal, Frame.succ, h810Pend])
          (by show fr8_15.env.size = _; rw [succ_setVal_env_size, show fr8_14.env.size = fr8_13.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h810Sz])
          (by change fr8_10.sessions = _; rw [h810Sess]; change fr8_5.sessions = _; rw [h85Sess]; change fr8_0.sessions = _; rw [h8Sess]; exact hfrSess)
          (by change fr8_10.borrows = _; rw [h810Bor]; change fr8_5.borrows = _; rw [h85Bor]; change fr8_0.borrows = _; rw [h8Bor]; exact hfrBor)
          hNext_r0 hNext_r1 hNext_r2 hNext_0 hNext_spF (by rw [hNext_ow]; exact hfrOWEx) hblksNext
      exact ⟨s', w', st', env', fr6, hrel', hck', hcR0Lt', hcR0', hcR2Lt',
        hEvSlot', by rw [← hNext_ow]; exact hEvOW', hEvNW', hblksTJ, hStepsIter.trans hStepsRest,
        h6B, h6Blk, h6St, h6W, h6Pend, h6Sz, h6Sess, h6Bor, h6R0, h6R2, h6_0, by rw [h6_ow, hNext_ow]⟩
    · exact ih i s w st o env prev fr (by omega) hprev hEvSlot hEvSl hEvOW hEvNW hrel hobj hwr0 hwr1 hld0 hld1
        hck hcR0Lt hcR0 hcR1Lt hcR1 hcR2Lt hcSlLt hcSl
        hfrB hfrBlk hfrSt hfrW hfrPend hfrSz hfrSess hfrBor hfrR0 hfrR1 hfrR2 hfr0 hfrSpF hfrOWEx hblks

/-! ## Section 4: `dynStringStore_tailJoin_clear` and `dynStringStore_sound` -/

/-- Steps `bTailJoin` -> `bClearLoop` on U and `nb6` -> `nb10` on N, then runs `dynStringStore_clearLoop`. -/
private theorem dynStringStore_tailJoin_clear {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {b : Body} {entry0 : EntryLocate} {payTy : TypeId}
    {slot oldWords startClear : Nat}
    {vSlot vOldWords vNewWords vStartClear vIdxC vNextCPhi vLocC vSlotIC vC : Nat}
    {locU : String} {locTy : Fe.Sonatina.Ty}
    {bidShortStore prevLongExit bidTailJoin bidClearLoop bidClearBody bidClearDone : Nat}
    {bTailJoin bClearLoop bClearBody bClearDone : HBlock}
    {nb6 nb10 nb11 nb12 : Block}
    {vOldW : ValueId}
    {sid6_0 sid6_1 sid6_2 : Nat} {vSc6 vScF6 : ValueId}
    {plR0_6 plR2_6 : Fe.IR.Place} {md6 : ReadMode} {fSc6 svSc6 : Fe.IR.Operand} {t10_6 : Fe.IR.Successor}
    {sid10_0 sid10_1 sid10_2 : Nat} {vI10 vIF10 vLt10 : ValueId}
    {plR2_10 : Fe.IR.Place} {md10 : ReadMode} {fI10 l10 r10 cnd10 : Fe.IR.Operand}
    {t11 t12 : Fe.IR.Successor}
    {sid11_0 sid11_1 sid11_2 sid11_3 sid11_4 sid11_5 sid11_6 sid11_7 sid11_8 sid11_9 : Nat}
    {v0_11 vKey11 vU0_11 v1_11 vI1_11 vNxt11 vNxtF11 vU1_11 : ValueId}
    {c0_11 cu0_11 c1_11 cu1_11 : SConst}
    {plR2a_11 plEnt11 plR2b_11 plR2c_11 : Fe.IR.Place} {md11a md11b : ReadMode}
    {sv0_11 l11 r11 fNxt11 svNxt11 : Fe.IR.Operand} {t10_11 : Fe.IR.Successor}
    {sid12_0 : Nat} {vU0_12 : ValueId} {cu0_12 : SConst}
    {rt0 rt2 : RootInfo} {cR0 cR2 n0 : Nat} {G : W} {s0 s : InterpState} {w : World}
    {st : Fe.Sonatina.H.State} {o : FOut} {env : HEnv} {prev : Nat} {fr6 : Frame} {rest : List Frame}
    (info : SolStringStorageInfo P b 0 payTy)
    (hperm : I.perm = true) (hslot : slot < 2 ^ 256) (hOW : oldWords < 2 ^ 256)
    (hroots0 : b.roots[0]? = some rt0)
    (hroots2 : b.roots[2]? = some rt2) (hrt2Slot : isRootSlot rt2 = true)
    (hent : b.entries.find? (·.collection == payTy) = some entry0)
    (hspE : entry0.space = some .storage) (hcod : entry0.codec = none)
    (hpinE : P.types[entry0.entryTy]?.map (·.pinned) = some none)
    (hn0CR2 : n0 ≤ cR2) (hobjN0 : ∀ e ∈ G.objs, e.cell < n0)
    (hnf : NoFlags b)
    (hbTJ : f.block? bidTailJoin = some bTailJoin)
    (hbTJP : bTailJoin.phis = [⟨vStartClear, .int 256, [(.imm 256 0, bidShortStore), (.var vNewWords, prevLongExit)]⟩] ∨
             bTailJoin.phis = [⟨vStartClear, .int 256, [(.var vNewWords, prevLongExit), (.imm 256 0, bidShortStore)]⟩])
    (hbTJB : bTailJoin.body = []) (hbTJT : bTailJoin.term = .base (.jump bidClearLoop))
    (hprevSLNe : bidShortStore ≠ prevLongExit) (hndTJ : [vSlot, vOldWords, vStartClear].Nodup)
    (hprev : (prev = bidShortStore ∧ startClear = 0) ∨
             (prev = prevLongExit ∧ evalOp env (.var vNewWords) = some (.int 256 startClear)))
    (hEvSlot : evalOp env (.var vSlot) = some (.int 256 slot))
    (hEvOW : evalOp env (.var vOldWords) = some (.int 256 oldWords))
    -- Clear loop U blocks
    (hbCL : f.block? bidClearLoop = some bClearLoop)
    (hbCLP : bClearLoop.phis = [⟨vIdxC, .int 256, [(.var vStartClear, bidTailJoin), (.var vNextCPhi, bidClearBody)]⟩])
    (hbCLB : bClearLoop.body = [⟨[(vC, .int 1)], .base (.cmp .lt (.var vIdxC) (.var vOldWords))⟩])
    (hbCLT : bClearLoop.term = .base (.br (.var vC) bidClearBody bidClearDone))
    (hbidCLNe : bidTailJoin ≠ bidClearBody)
    (hndCL : [vSlot, vOldWords, vStartClear, vIdxC, vC].Nodup)
    (hbCB : f.block? bidClearBody = some bClearBody) (hbCBP : bClearBody.phis = [])
    (hbCBB : bClearBody.body =
      [⟨[(vLocC, locTy)],
         .base (.call locU [.var vSlot, .var vSlot, .var vIdxC])⟩,
       ⟨[(vSlotIC, .int 256)], .extractConst (.var vLocC) 0⟩,
       ⟨[], .base (.evm .sstore [.var vSlotIC, .imm 256 0])⟩,
       ⟨[(vNextCPhi, .int 256)], .base (.bin .add (.var vIdxC) (.imm 256 1))⟩])
    (hbCBT : bClearBody.term = .base (.jump bidClearLoop))
    (hndCB : [vSlot, vOldWords, vIdxC, vLocC, vSlotIC, vNextCPhi].Nodup)
    (hbCD : f.block? bidClearDone = some bClearDone)
    (hbCDP : bClearDone.phis = []) (hbCDB : bClearDone.body = []) (hbCDT : bClearDone.term = .base (.ret []))
    -- N blocks nb6, nb10, nb11, nb12
    (hnb6 : b.blocks[6]? = some nb6) (hnb10 : b.blocks[10]? = some nb10)
    (hnb11 : b.blocks[11]? = some nb11) (hnb12 : b.blocks[12]? = some nb12)
    (hp10 : nb10.params = #[]) (hp11 : nb11.params = #[]) (hp12 : nb12.params = #[])
    (hss6 : nb6.statements.toList =
      [⟨sid6_0, .define vSc6 (.load plR0_6 md6)⟩,
       ⟨sid6_1, .define vScF6 (.forward fSc6)⟩,
       ⟨sid6_2, .store plR2_6 svSc6⟩])
    (htm6 : nb6.terminator = .goto t10_6)
    (hvSc6Lt : vSc6 < b.values.size) (hvScF6Lt : vScF6 < b.values.size)
    (hnd6 : [0, vOldW, vSc6, vScF6].Nodup)
    (hplR0_6 : plR0_6.base = .root 0 ∧ plR0_6.path = #[]) (hfSc6V : fSc6.value = vSc6)
    (hplR2_6 : plR2_6.base = .root 2 ∧ plR2_6.path = #[]) (hsvSc6V : svSc6.value = vScF6)
    (ht10_6B : t10_6.block = 10) (ht10_6A : t10_6.args = #[])
    (hss10 : nb10.statements.toList =
      [⟨sid10_0, .define vI10 (.load plR2_10 md10)⟩,
       ⟨sid10_1, .define vIF10 (.forward fI10)⟩,
       ⟨sid10_2, .define vLt10 (.binary (.comp .lt) l10 r10)⟩])
    (htm10 : nb10.terminator = .branch cnd10 t11 t12)
    (hvI10Lt : vI10 < b.values.size) (hvIF10Lt : vIF10 < b.values.size) (hvLt10Lt : vLt10 < b.values.size)
    (hnd10 : [0, vOldW, vI10, vIF10, vLt10].Nodup)
    (htuIF10 : isU256Val P b vIF10 = true)
    (hplR2_10 : plR2_10.base = .root 2 ∧ plR2_10.path = #[])
    (hfI10V : fI10.value = vI10) (hl10V : l10.value = vIF10) (hr10V : r10.value = vOldW)
    (hcnd10V : cnd10.value = vLt10)
    (ht11B : t11.block = 11) (ht11A : t11.args = #[]) (ht12B : t12.block = 12) (ht12A : t12.args = #[])
    (hss11 : nb11.statements.toList =
      [⟨sid11_0, .define v0_11 (.const c0_11)⟩,
       ⟨sid11_1, .define vKey11 (.load plR2a_11 md11a)⟩,
       ⟨sid11_2, .store plEnt11 sv0_11⟩,
       ⟨sid11_3, .define vU0_11 (.const cu0_11)⟩,
       ⟨sid11_4, .define v1_11 (.const c1_11)⟩,
       ⟨sid11_5, .define vI1_11 (.load plR2b_11 md11b)⟩,
       ⟨sid11_6, .define vNxt11 (.binary (.add .wrapping) l11 r11)⟩,
       ⟨sid11_7, .define vNxtF11 (.forward fNxt11)⟩,
       ⟨sid11_8, .store plR2c_11 svNxt11⟩,
       ⟨sid11_9, .define vU1_11 (.const cu1_11)⟩])
    (htm11 : nb11.terminator = .goto t10_11)
    (hv011Lt : v0_11 < b.values.size) (hvKey11Lt : vKey11 < b.values.size) (hvU011Lt : vU0_11 < b.values.size)
    (hv111Lt : v1_11 < b.values.size) (hvI111Lt : vI1_11 < b.values.size) (hvNxt11Lt : vNxt11 < b.values.size)
    (hvNxtF11Lt : vNxtF11 < b.values.size) (hvU111Lt : vU1_11 < b.values.size)
    (hnd11 : [0, vOldW, v0_11, vKey11, vU0_11, v1_11, vI1_11, vNxt11, vNxtF11, vU1_11].Nodup)
    (htuI111 : isU256Val P b vI1_11 = true)
    (hc0_11 : sconstInt? P c0_11 = some 0)
    (hplR2a_11 : plR2a_11.base = .root 2 ∧ plR2a_11.path = #[])
    (hplEnt11B : plEnt11.base = .capabilityTarget 0) (hplEnt11P : plEnt11.path.toList = [.field 0, .entry vKey11])
    (hplEnt11Ty : isIntTy P plEnt11.ty 256 false = true) (hsv0_11V : sv0_11.value = v0_11)
    (hcu0_11 : sconstUnitIs cu0_11 = true) (hc1_11 : sconstInt? P c1_11 = some 1)
    (hplR2b_11 : plR2b_11.base = .root 2 ∧ plR2b_11.path = #[])
    (hl11V : l11.value = vI1_11) (hr11V : r11.value = v1_11) (hfNxt11V : fNxt11.value = vNxt11)
    (hplR2c_11 : plR2c_11.base = .root 2 ∧ plR2c_11.path = #[]) (hsvNxt11V : svNxt11.value = vNxtF11)
    (hcu1_11 : sconstUnitIs cu1_11 = true) (ht10_11B : t10_11.block = 10) (ht10_11A : t10_11.args = #[])
    (hss12 : nb12.statements.toList = [⟨sid12_0, .define vU0_12 (.const cu0_12)⟩])
    (htm12 : nb12.terminator = .return none)
    (hvU012Lt : vU0_12 < b.values.size) (hcu0_12 : sconstUnitIs cu0_12 = true)
    (hlocOk : payloadLocateOk P S.module locU entry0.locate = true)
    -- Current state at bTailJoin / nb6
    (hrel : StRel G s w st) (hck : CellsKeep n0 s0 s G G)
    (hcR0 : s.cells[cR0]? = some (some (.int startClear))) (hcR2Lt : cR2 < s.cells.size)
    (h6B : fr6.body = b) (h6Blk : fr6.block = 6) (h6St : fr6.stmt = 0) (h6W : fr6.work = [])
    (h6Pend : fr6.pending = none) (h6Sz : fr6.env.size = b.values.size)
    (h6Sess : fr6.sessions = #[]) (h6Bor : fr6.borrows = #[])
    (h6R0 : fr6.roots[0]? = some (some (.cell cR0 [])))
    (h6R2 : fr6.roots[2]? = some (some (.cell cR2 [])))
    (h6_0 : fr6.env[0]? = some (some (.ref (.host .storage slot none))))
    (h6_ow : fr6.env[vOldW]? = some (some (.int oldWords)))
    (hblksTJ : ExecBlocks S I f env (some prev) bidTailJoin st o) :
    ∃ s' w' st' frRet,
      o = .ret [] st' ∧ StRel G s' w' st' ∧ CellsKeep n0 s0 s' G G ∧
      Steps P (specHost regionLen creations) I ⟨fr6 :: rest⟩ s w ⟨frRet :: rest⟩ s' w' ∧
      AtReturn frRet unitValue := by
  -- U: bTailJoin -> bClearLoop
  have hblksCL : ExecBlocks S I f (env.insert vStartClear (.int 256 startClear)) (some bidTailJoin) bidClearLoop st o := by
    rcases hbTJP with hphi | hphi
    · obtain ⟨boTJ, hbmTJ, hresTJ⟩ := hblocks_step_phi1_2 (val := .int 256 startClear) (hrun := hblksTJ) hbTJ hphi (by
        rcases hprev with ⟨rfl, rfl⟩ | ⟨rfl, hnw⟩
        · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp]
        · simp only [beq_eq_false_iff_ne.mpr hprevSLNe.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            Option.bind_some, hnw])
      rw [hbTJB] at hbmTJ; have hboTJ := hbody_nil_eq hbmTJ; subst hboTJ; dsimp only at hresTJ
      exact hblocks_jump_next_ds hbTJT hresTJ
    · obtain ⟨boTJ, hbmTJ, hresTJ⟩ := hblocks_step_phi1_2 (val := .int 256 startClear) (hrun := hblksTJ) hbTJ hphi (by
        rcases hprev with ⟨rfl, rfl⟩ | ⟨rfl, hnw⟩
        · simp only [beq_eq_false_iff_ne.mpr hprevSLNe, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            Option.bind_some, evalOp]
        · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, hnw])
      rw [hbTJB] at hbmTJ; have hboTJ := hbody_nil_eq hbmTJ; subst hboTJ; dsimp only at hresTJ
      exact hblocks_jump_next_ds hbTJT hresTJ
  -- N: nb6 -> nb10
  have hSt6 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid6_0, .define vSc6 (.load plR0_6 md6)⟩,
        ⟨sid6_1, .define vScF6 (.forward fSc6)⟩,
        ⟨sid6_2, .store plR2_6 svSc6⟩][k]? = some st_k) → nb6.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss6]; exact hk
  have hSt6End : nb6.statements[3]? = none := by rw [← Array.getElem?_toList, hss6]; rfl
  have hplR0_6Eq : plR0_6 = ⟨.root 0, #[], plR0_6.ty⟩ := by cases plR0_6; simp at hplR0_6; simp [hplR0_6.1, hplR0_6.2]
  have hplR2_6Eq : plR2_6 = ⟨.root 2, #[], plR2_6.ty⟩ := by cases plR2_6; simp at hplR2_6; simp [hplR2_6.1, hplR2_6.2]
  have hN6_0 : Steps P (specHost regionLen creations) I ⟨fr6 :: rest⟩ s w
      ⟨(fr6.setVal vSc6 (.int startClear)).succ :: rest⟩ s w :=
    steps_load_rootK_ds
      ⟨h6B ▸ hnf, by rw [h6B, h6Blk]; exact hnb6, by rw [h6St, ← hplR0_6Eq]; exact hSt6 0 _ rfl, h6W⟩
      (h6B ▸ hroots0) h6R0 hcR0 (by rw [h6Sz]; exact hvSc6Lt)
  let fr6_1 := (fr6.setVal vSc6 (.int startClear)).succ
  have hN6_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr6_1) (rest := rest) (s := s) (w := w)
    ⟨h6B ▸ hnf, by show fr6.body.blocks[fr6.block]? = _; rw [h6B, h6Blk]; exact hnb6,
     by show nb6.statements[fr6.stmt + 1]? = _; rw [h6St]; exact hSt6 1 _ rfl, rfl⟩
    (by rw [hfSc6V]; exact succ_setVal_env_self (fr := fr6) (by rw [h6Sz]; exact hvSc6Lt))
    (by rw [succ_setVal_env_size, h6Sz]; exact hvScF6Lt)
  let fr6_2 := (fr6_1.setVal vScF6 (.int startClear)).succ
  let sC0 : InterpState := { s with cells := s.cells.set! cR2 (some (.int startClear)) }
  have h62_r2 : fr6_2.roots[2]? = some (some (.cell cR2 [])) :=
    succ_setVal_rootK_ds (h6B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h6B ▸ hroots2) hrt2Slot h6R2)
  have hN6_2 : Steps P (specHost regionLen creations) I ⟨fr6_2 :: rest⟩ s w ⟨fr6_2.succ :: rest⟩ sC0 w :=
    steps_store_rootK_ds
      ⟨h6B ▸ hnf, by show fr6.body.blocks[fr6.block]? = _; rw [h6B, h6Blk]; exact hnb6,
       by show nb6.statements[fr6.stmt + 1 + 1]? = _; rw [h6St, ← hplR2_6Eq]; exact hSt6 2 _ rfl, rfl⟩
      (h6B ▸ hroots2) h62_r2
      (by rw [hsvSc6V]; exact succ_setVal_env_self (fr := fr6_1) (by rw [succ_setVal_env_size, h6Sz]; exact hvScF6Lt))
      hcR2Lt
  let fr6_3 := fr6_2.succ
  have hG10 : StepTo P (specHost regionLen creations) I ⟨fr6_3 :: rest⟩ sC0 w
      ⟨{ fr6_3 with block := 10, stmt := 0, work := [] } :: rest⟩ sC0 w := by
    have h := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr6_3) (blk := nb6) (tgtBlk := nb10) (tgt := t10_6)
      (rest := rest) (s := sC0) (w := w)
      (h6B ▸ hnf) (by show fr6.body.blocks[fr6.block]? = _; rw [h6B, h6Blk]; exact hnb6)
      (by show nb6.statements[fr6.stmt + 1 + 1 + 1]? = none; rw [h6St]; exact hSt6End) rfl htm6
      (by show fr6.body.blocks[t10_6.block]? = some nb10; rw [h6B, ht10_6B]; exact hnb10) hp10 ht10_6A
    simpa [ht10_6B] using h
  let fr10 : Frame := { fr6_3 with block := 10, stmt := 0, work := [] }
  have hrelC0 : StRel G sC0 w st := stRel_setCell_fresh_ds hrel hn0CR2 hobjN0
  have hckC0 : CellsKeep n0 s0 sC0 G G := cellsKeep_setCell_fresh_ds hck hn0CR2 hcR2Lt hobjN0
  have hcR2LtC0 : cR2 < sC0.cells.size := by simpa [sC0, Array.size_set!] using hcR2Lt
  have hcR2C0 : sC0.cells[cR2]? = some (some (.int startClear)) := by simp [sC0, hcR2Lt]
  have h10_r2 : fr10.roots[2]? = some (some (.cell cR2 [])) := h62_r2
  have h10_0 : fr10.env[0]? = some (some (.ref (.host .storage slot none))) := by
    show fr6_2.env[0]? = _
    rw [succ_setVal_env_ne (nodup_ne_ds hnd6 (i := 0) (j := 3) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd6 (i := 0) (j := 2) rfl rfl (by decide))]; exact h6_0
  have h10_ow : fr10.env[vOldW]? = some (some (.int oldWords)) := by
    show fr6_2.env[vOldW]? = _
    rw [succ_setVal_env_ne (nodup_ne_ds hnd6 (i := 1) (j := 3) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd6 (i := 1) (j := 2) rfl rfl (by decide))]; exact h6_ow
  obtain ⟨s', w', st', frRet, hoRet, hrel', hck', hStepsCL, hRet⟩ :=
    dynStringStore_clearLoop (rest := rest) (_startClear := startClear)
      info hperm hslot hOW hroots2 hrt2Slot hent hspE hcod hpinE hn0CR2 hobjN0 hnf
      hbCL hbCLP hbCLB hbCLT hbidCLNe hndCL hbCB hbCBP hbCBB hbCBT hndCB hbCD hbCDP hbCDB hbCDT
      hnb10 hnb11 hnb12 hp10 hp11 hp12
      hss10 htm10 hvI10Lt hvIF10Lt hvLt10Lt hnd10 htuIF10 hplR2_10 hfI10V hl10V hr10V hcnd10V ht11B ht11A ht12B ht12A
      hss11 htm11 hv011Lt hvKey11Lt hvU011Lt hv111Lt hvI111Lt hvNxt11Lt hvNxtF11Lt hvU111Lt hnd11 htuI111
      hc0_11 hplR2a_11 hplEnt11B hplEnt11P hplEnt11Ty hsv0_11V hcu0_11 hc1_11 hplR2b_11 hl11V hr11V hfNxt11V
      hplR2c_11 hsvNxt11V hcu1_11 ht10_11B ht10_11A hss12 htm12 hvU012Lt hcu0_12 hlocOk
      (oldWords - startClear) startClear sC0 w st o (env.insert vStartClear (.int 256 startClear)) bidTailJoin fr10
      (Nat.le_refl _) (.inl ⟨rfl, by simp only [evalOp, Std.TreeMap.getElem?_insert_self]⟩)
      (by simp only [evalOp, env_get_ne (nodup_ne_ds hndTJ (i := 2) (j := 0) rfl rfl (by decide))]; exact hEvSlot)
      (by simp only [evalOp, env_get_ne (nodup_ne_ds hndTJ (i := 2) (j := 1) rfl rfl (by decide))]; exact hEvOW)
      hrelC0 hckC0 hcR2LtC0 hcR2C0
      h6B rfl rfl rfl h6Pend
      (by change fr6_2.env.size = b.values.size; rw [succ_setVal_env_size, succ_setVal_env_size, h6Sz])
      h6Sess h6Bor h10_r2 h10_0 h10_ow hblksCL
  exact ⟨s', w', st', frRet, hoRet, hrel', hck',
    hN6_0.trans (.step hN6_1 (hN6_2.trans (.step hG10 hStepsCL))), hRet⟩

/-- Prefix of the short branch (`bNewShort` + `nb4[0..3]`): computes `pw0 = payload_word(0)` and ends session `vSp`. -/
private theorem dynStringStore_shortPrefix {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {gN : FuncId} {b : Body}
    {slot oldWords len baseOff objBlk : Nat} {e : HeapEntry}
    {_vSlot vSliceObj _vOldWords _vNewLen vShortPw : Nat}
    {pwU : String} {pwN : FuncId}
    {bidOldJoin bidNewShort bidShortMid prevShort bidShortStore : Nat}
    {bNewShort : HBlock} {nb4 : Block}
    {vSp vSpF vOldW vNewLenN : ValueId}
    {sid4_0 sid4_1 sid4_2 sid4_3 sid4_4 sid4_5 sid4_6 sid4_7 sid4_8 sid4_9 : Nat}
    {v0_4 vMS4 vPw4 v2_4 vMul4 vOr4 vU0_4 vU1_4 : ValueId}
    {c0_4 c2_4 cu0_4 : SConst} {plSp4 plS0_4 : Fe.IR.Place}
    {csP4 : String} {aP4 : Array Fe.IR.Operand} {eP4 : Array Fe.IR.EffectArg}
    {l4_1 r4_1 l4_2 r4_2 svOr4 fu0_4 : Fe.IR.Operand}
    {rt0 rt2 : RootInfo} {cR0 cR2 cSl : Nat} {G : W} {s3 : InterpState} {w : World}
    {st2 : Fe.Sonatina.H.State} {o : FOut} {envNS0 : HEnv} {fr4_0 suspSpan : Frame} {rest : List Frame}
    (he : e ∈ G.heap) (hfit : baseOff + len ≤ e.len)
    (hwrE : ∀ j < len, Written G e.block (baseOff + j))
    (hbaseOff : baseOff + len < 2 ^ 256)
    (hroots0 : b.roots[0]? = some rt0) (hrt0Slot : isRootSlot rt0 = true)
    (hroots2 : b.roots[2]? = some rt2) (hrt2Slot : isRootSlot rt2 = true)
    (hcapSpF : hasCapTargetDS P b vSpF = true) (hnf : NoFlags b)
    (hbNS : f.block? bidNewShort = some bNewShort) (hbNSP : bNewShort.phis = [])
    (hbNSB : bNewShort.body = [⟨[(vShortPw, .int 256)], .base (.call pwU [.var vSliceObj, .imm 256 0])⟩])
    (hbNST : bNewShort.term = .base (.jump bidShortMid))
    (hskipShort : skipEmptyJumps f 8 bidNewShort bidShortMid = some (prevShort, bidShortStore))
    (hnb4 : b.blocks[4]? = some nb4)
    (hss4 : nb4.statements.toList =
      [⟨sid4_0, .define v0_4 (.const c0_4)⟩, ⟨sid4_1, .define vMS4 (.makeView plSp4 .read)⟩,
       ⟨sid4_2, .define vPw4 (.call csP4 pwN aP4 eP4)⟩, ⟨sid4_3, .end vSp⟩,
       ⟨sid4_4, .define v2_4 (.const c2_4)⟩, ⟨sid4_5, .define vMul4 (.binary (.mul .wrapping) l4_1 r4_1)⟩,
       ⟨sid4_6, .define vOr4 (.binary .bitOr l4_2 r4_2)⟩, ⟨sid4_7, .store plS0_4 svOr4⟩,
       ⟨sid4_8, .define vU0_4 (.const cu0_4)⟩, ⟨sid4_9, .define vU1_4 (.forward fu0_4)⟩])
    (hv04Lt : v0_4 < b.values.size) (hvMS4Lt : vMS4 < b.values.size) (hvPw4Lt : vPw4 < b.values.size)
    (hnd4N : [0, vSp, vSpF, vOldW, vNewLenN, v0_4, vMS4, vPw4, v2_4, vMul4, vOr4, vU0_4, vU1_4].Nodup)
    (hc04 : sconstInt? P c0_4 = some 0) (hplSp4 : plSp4.base = .capabilityTarget vSpF ∧ plSp4.path = #[])
    (haP4 : callArgsIs aP4 eP4 [vMS4, v0_4] = true)
    (hpwOk : payloadWordOk P S.module pwU pwN = true)
    (hslide : ∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
      cEnd.pending = some ⟨.slide, #[]⟩ → NoFlags cEnd.body →
      (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
      Steps P (specHost regionLen creations) I ⟨suspSpan :: cEnd :: restE⟩ sE wE
        ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE)
    (hrelS3 : StRel G s3 w st2)
    (hobj2 : ObjBlock st2 objBlk 64)
    (hwrObj0 : (st2.cellsAt objBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hwrObj1 : (st2.cellsAt objBlk 32 32).all Fe.Sonatina.H.MByte.written = true)
    (hldObj0 : st2.load objBlk 0 (.int 256) = some (.ptr e.block baseOff))
    (hldObj1 : st2.load objBlk 32 (.int 256) = some (.int 256 len))
    (hcSl3 : s3.cells[cSl]? = some (some (.agg #[.ptr (e.addr + baseOff), .int len])))
    (hNS0_obj : envNS0[vSliceObj]? = some (.ptr objBlk 0))
    (hblksNS : ExecBlocks S I f envNS0 (some bidOldJoin) bidNewShort st2 o)
    (h40F : fr4_0.func = gN) (h40B : fr4_0.body = b) (h40Blk : fr4_0.block = 4) (h40St : fr4_0.stmt = 0)
    (h40W : fr4_0.work = []) (h40Pend : fr4_0.pending = none) (h40Sz : fr4_0.env.size = b.values.size)
    (h40SessEq : fr4_0.sessions = #[(vSp, suspSpan, #[])]) (h40BorEq : fr4_0.borrows = #[])
    (h40_r0 : fr4_0.roots[0]? = some (some (.cell cR0 [])))
    (h40_r2 : fr4_0.roots[2]? = some (some (.cell cR2 [])))
    (h40_0 : fr4_0.env[0]? = some (some (.ref (.host .storage slot none))))
    (h40_spF : fr4_0.env[vSpF]? = some (some (.ref (.cell cSl []))))
    (h40_ow : fr4_0.env[vOldW]? = some (some (.int oldWords)))
    (h40_nl : fr4_0.env[vNewLenN]? = some (some (.int len))) :
    let pw0 := payloadWordVal w (e.addr + baseOff) len 0
    ∃ fr4_4 : Frame,
      pw0 < 2 ^ 256 ∧
      ExecBlocks S I f (envNS0.insert vShortPw (.int 256 pw0)) (some prevShort) bidShortStore st2 o ∧
      Steps P (specHost regionLen creations) I ⟨fr4_0 :: rest⟩ s3 w ⟨fr4_4 :: rest⟩ s3 w ∧
      fr4_4.func = gN ∧ fr4_4.body = b ∧ fr4_4.block = 4 ∧ fr4_4.stmt = 4 ∧ fr4_4.work = [] ∧
      fr4_4.pending = none ∧ fr4_4.env.size = b.values.size ∧ fr4_4.sessions = #[] ∧ fr4_4.borrows = #[] ∧
      fr4_4.roots[0]? = some (some (.cell cR0 [])) ∧ fr4_4.roots[2]? = some (some (.cell cR2 [])) ∧
      fr4_4.env[0]? = some (some (.ref (.host .storage slot none))) ∧
      fr4_4.env[vOldW]? = some (some (.int oldWords)) ∧
      fr4_4.env[vNewLenN]? = some (some (.int len)) ∧
      fr4_4.env[vPw4]? = some (some (.int pw0)) := by
  intro pw0
  obtain ⟨viSp, tiSp, ckSp, stySp, hviSp, htiSp, htkSp⟩ := hasCapTargetDS_spec hcapSpF
  obtain ⟨boNS, hbmNS, hresNS⟩ := hblocks_step_body hbNS hbNSP hblksNS
  rw [hbNSB] at hbmNS
  obtain ⟨oPw, hcPw, hbmNS1⟩ := hbody_call_out_ds (vs := [.ptr objBlk 0, .int 256 0]) hbmNS (by
    show [Fe.Sonatina.Operand.var vSliceObj, Fe.Sonatina.Operand.imm 256 0].mapM (evalOp envNS0) = _
    simp only [List.mapM_cons, List.mapM_nil, evalOp, hNS0_obj, pure_bind]; rfl)
  obtain ⟨hoPw, hpw0Lt, _⟩ := payloadWord_sound (regionLen := regionLen) (creations := creations) (I := I)
    (e := e) (objBlk := objBlk) (baseOff := baseOff) (len := len) (off := 0) (cSl := cSl) (rest := [])
    hpwOk hrelS3 he hobj2 hwrObj0 hwrObj1 hldObj0 hldObj1 hcSl3 hfit hwrE hbaseOff (by decide) hcPw
  subst hoPw
  obtain ⟨envNS1, hbvNS1, hbmNS2⟩ := hbmNS1
  have henvNS1 := bindVals_one_eq hbvNS1; subst henvNS1
  have hboNS := hbody_nil_eq hbmNS2; subst hboNS; dsimp only at hresNS
  have hblksSS := skipEmptyJumps_exec hskipShort (hblocks_jump_next_ds hbNST hresNS)
  have hSt4 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid4_0, .define v0_4 (.const c0_4)⟩, ⟨sid4_1, .define vMS4 (.makeView plSp4 .read)⟩,
        ⟨sid4_2, .define vPw4 (.call csP4 pwN aP4 eP4)⟩, ⟨sid4_3, .end vSp⟩,
        ⟨sid4_4, .define v2_4 (.const c2_4)⟩, ⟨sid4_5, .define vMul4 (.binary (.mul .wrapping) l4_1 r4_1)⟩,
        ⟨sid4_6, .define vOr4 (.binary .bitOr l4_2 r4_2)⟩, ⟨sid4_7, .store plS0_4 svOr4⟩,
        ⟨sid4_8, .define vU0_4 (.const cu0_4)⟩, ⟨sid4_9, .define vU1_4 (.forward fu0_4)⟩][k]? = some st_k) →
      nb4.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss4]; exact hk
  have hplSp4Eq : plSp4 = ⟨.capabilityTarget vSpF, #[], plSp4.ty⟩ := by cases plSp4; simp at hplSp4; simp [hplSp4.1, hplSp4.2]
  have hN4_0 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr4_0) (rest := rest) (s := s3) (w := w)
    ⟨h40B ▸ hnf, by rw [h40B, h40Blk]; exact hnb4, by rw [h40St]; exact hSt4 0 _ rfl, h40W⟩
    hc04 (by decide) (by rw [h40Sz]; exact hv04Lt)
  let fr4_1 := (fr4_0.setVal v0_4 (.int 0)).succ
  have hN4_1 : Steps P (specHost regionLen creations) I ⟨fr4_1 :: rest⟩ s3 w
      ⟨(fr4_1.setVal vMS4 (.ref (.cell cSl []))).succ :: rest⟩ s3 w :=
    steps_makeView_capTarget
      ⟨h40B ▸ hnf, by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4,
       by show nb4.statements[fr4_0.stmt + 1]? = _; rw [h40St, ← hplSp4Eq]; exact hSt4 1 _ rfl, rfl⟩
      (by show fr4_0.body.values[vSpF]? = _; rw [h40B]; exact hviSp) htiSp htkSp
      (by rw [succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 2) (j := 5) rfl rfl (by decide))]; exact h40_spF)
      (by rw [succ_setVal_env_size, h40Sz]; exact hvMS4Lt)
  let fr4_2 := (fr4_1.setVal vMS4 (.ref (.cell cSl []))).succ
  obtain ⟨heP4, hmaP4⟩ := mapM_args_2_ds (fr := fr4_2) haP4
    (succ_setVal_env_self (fr := fr4_1) (by rw [succ_setVal_env_size, h40Sz]; exact hvMS4Lt))
    (by rw [succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 5) (j := 6) rfl rfl (by decide))]
        exact succ_setVal_env_self (fr := fr4_0) (by rw [h40Sz]; exact hv04Lt))
  subst heP4
  have hpwBody : (bodyOf P pwN).isSome = true := by
    unfold payloadWordOk at hpwOk; split at hpwOk; swap; · cases hpwOk
    rename_i hbPw; simp [hbPw]
  have hPwRet := (payloadWord_sound (regionLen := regionLen) (creations := creations) (I := I)
    (e := e) (objBlk := objBlk) (baseOff := baseOff) (len := len) (off := 0) (cSl := cSl)
    (rest := { fr4_2 with work := [], pending := some ⟨.define vPw4, #[]⟩ } :: rest)
    hpwOk hrelS3 he hobj2 hwrObj0 hwrObj1 hldObj0 hldObj1 hcSl3 hfit hwrE hbaseOff (by decide) hcPw).2.2
  have hN4_2 : Steps P (specHost regionLen creations) I ⟨fr4_2 :: rest⟩ s3 w
      ⟨(fr4_2.setVal vPw4 (.int pw0)).succ :: rest⟩ s3 w :=
    steps_call_body_define
      ⟨h40B ▸ hnf, by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4,
       by show nb4.statements[fr4_0.stmt + 1 + 1]? = _; rw [h40St]; exact hSt4 2 _ rfl, rfl⟩
      hmaP4 hpwBody (by rw [succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvPw4Lt) h40Pend hPwRet
  let fr4_3 := (fr4_2.setVal vPw4 (.int pw0)).succ
  have hN4_3 : Steps P (specHost regionLen creations) I ⟨fr4_3 :: rest⟩ s3 w
      ⟨{ fr4_3 with sessions := #[], pending := none, work := [] }.succ :: rest⟩ s3 w :=
    steps_end_session
      ⟨h40B ▸ hnf, by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4,
       by show nb4.statements[fr4_0.stmt + 1 + 1 + 1]? = _; rw [h40St]; exact hSt4 3 _ rfl, rfl⟩
      h40SessEq
      (hslide { fr4_3 with sessions := #[], pending := some ⟨.slide, #[]⟩ } s3 w rest rfl
        (h40B ▸ hnf) ⟨nb4, _, by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4,
          by show nb4.statements[fr4_0.stmt + 1 + 1 + 1]? = _; rw [h40St]; exact hSt4 3 _ rfl⟩)
  let fr4_4_raw : Frame := { fr4_3 with sessions := #[], pending := none, work := [] }.succ
  obtain ⟨fr4_4, hfr4_4Eq, h44F, h44B, h44Blk, h44St, h44W, h44Pend, h44Rts, h44Sz, h44Env, h44Sess, h44Bor, _⟩ :=
    frame_seal_ds (fr := fr4_4_raw) (f := gN) (b := b) (blk := 4) (st := 4) (rs := fr4_4_raw.roots) (n := b.values.size)
      h40F h40B h40Blk (by show fr4_0.stmt + 1 + 1 + 1 + 1 = 4; rw [h40St])
      rfl rfl rfl (by simp only [fr4_4_raw, fr4_3, fr4_2, fr4_1, succ_setVal_env_size, show ({ fr4_3 with sessions := #[], pending := none, work := [] } : Frame).succ.env.size = fr4_3.env.size from rfl, h40Sz])
  refine ⟨fr4_4, hpw0Lt, hblksSS, ?_, h44F, h44B, h44Blk, h44St, h44W, h44Pend, h44Sz,
    by rw [h44Sess]; rfl, by rw [h44Bor]; exact h40BorEq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hfr4_4Eq]; exact .step hN4_0 (hN4_1.trans (hN4_2.trans hN4_3))
  · rw [h44Rts]; show fr4_3.roots[0]? = _
    exact succ_setVal_rootK_ds (h40B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h40B ▸ hroots0) hrt0Slot
      (succ_setVal_rootK_ds (h40B ▸ hroots0) hrt0Slot h40_r0))
  · rw [h44Rts]; show fr4_3.roots[2]? = _
    exact succ_setVal_rootK_ds (h40B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h40B ▸ hroots2) hrt2Slot
      (succ_setVal_rootK_ds (h40B ▸ hroots2) hrt2Slot h40_r2))
  · rw [h44Env]; change fr4_3.env[0]? = _
    rw [succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 0) (j := 7) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 0) (j := 6) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 0) (j := 5) rfl rfl (by decide))]; exact h40_0
  · rw [h44Env]; change fr4_3.env[vOldW]? = _
    rw [succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 3) (j := 7) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 3) (j := 6) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 3) (j := 5) rfl rfl (by decide))]; exact h40_ow
  · rw [h44Env]; change fr4_3.env[vNewLenN]? = _
    rw [succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 4) (j := 7) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 4) (j := 6) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 4) (j := 5) rfl rfl (by decide))]; exact h40_nl
  · rw [h44Env]; change fr4_3.env[vPw4]? = _
    exact succ_setVal_env_self (fr := fr4_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvPw4Lt)

/-- Executes the short branch (`len < 32`): `bNewShort`/`bShortStore`/`nb4`,
    followed by `dynStringStore_tailJoin_clear` when `I.perm = true`. -/
private theorem dynStringStore_shortBranch {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {gN : FuncId} {b : Body} {entry0 : EntryLocate} {payTy : TypeId}
    {slot oldWords len baseOff objBlk : Nat} {e : HeapEntry}
    {vSlot vSliceObj vOldWords vNewLen vShortPw vMul2S vWordS vNewWords
     vStartClear vIdxC vNextCPhi vLocC vSlotIC vC : Nat}
    {locTy : Fe.Sonatina.Ty}
    {pwU locU : String} {pwN : FuncId}
    {bidOldJoin bidNewShort bidShortMid prevShort bidShortStore
     prevLongExit bidTailJoin bidClearLoop bidClearBody bidClearDone : Nat}
    {bNewShort bShortStore bTailJoin bClearLoop bClearBody bClearDone : HBlock}
    {nb4 nb6 nb10 nb11 nb12 : Block}
    {vSp vSpF vOldW vNewLenN : ValueId}
    {sid4_0 sid4_1 sid4_2 sid4_3 sid4_4 sid4_5 sid4_6 sid4_7 sid4_8 sid4_9 : Nat}
    {v0_4 vMS4 vPw4 v2_4 vMul4 vOr4 vU0_4 vU1_4 : ValueId}
    {c0_4 c2_4 cu0_4 : SConst} {plSp4 plS0_4 : Fe.IR.Place}
    {csP4 : String} {aP4 : Array Fe.IR.Operand} {eP4 : Array Fe.IR.EffectArg}
    {l4_1 r4_1 l4_2 r4_2 svOr4 fu0_4 : Fe.IR.Operand} {t6_4 : Fe.IR.Successor}
    {sid6_0 sid6_1 sid6_2 : Nat} {vSc6 vScF6 : ValueId}
    {plR0_6 plR2_6 : Fe.IR.Place} {md6 : ReadMode} {fSc6 svSc6 : Fe.IR.Operand} {t10_6 : Fe.IR.Successor}
    {sid10_0 sid10_1 sid10_2 : Nat} {vI10 vIF10 vLt10 : ValueId}
    {plR2_10 : Fe.IR.Place} {md10 : ReadMode} {fI10 l10 r10 cnd10 : Fe.IR.Operand} {t11 t12 : Fe.IR.Successor}
    {sid11_0 sid11_1 sid11_2 sid11_3 sid11_4 sid11_5 sid11_6 sid11_7 sid11_8 sid11_9 : Nat}
    {v0_11 vKey11 vU0_11 v1_11 vI1_11 vNxt11 vNxtF11 vU1_11 : ValueId}
    {c0_11 cu0_11 c1_11 cu1_11 : SConst}
    {plR2a_11 plEnt11 plR2b_11 plR2c_11 : Fe.IR.Place} {md11a md11b : ReadMode}
    {sv0_11 l11 r11 fNxt11 svNxt11 : Fe.IR.Operand} {t10_11 : Fe.IR.Successor}
    {sid12_0 : Nat} {vU0_12 : ValueId} {cu0_12 : SConst}
    {rt0 rt2 : RootInfo} {cR0 cR2 cSl n0 : Nat} {G : W} {s0 s3 : InterpState} {w : World}
    {st2 : Fe.Sonatina.H.State} {o : FOut} {envNS0 : HEnv} {fr4_0 suspSpan : Frame} {rest : List Frame}
    (info : SolStringStorageInfo P b 0 payTy)
    (hslot : slot < 2 ^ 256) (hOW : oldWords < 2 ^ 256) (hshort : len < 32)
    (he : e ∈ G.heap) (hfit : baseOff + len ≤ e.len)
    (hwrE : ∀ j < len, Written G e.block (baseOff + j))
    (hbaseOff : baseOff + len < 2 ^ 256)
    (hroots0 : b.roots[0]? = some rt0) (hrt0Slot : isRootSlot rt0 = true)
    (hroots2 : b.roots[2]? = some rt2) (hrt2Slot : isRootSlot rt2 = true)
    (hent : b.entries.find? (·.collection == payTy) = some entry0)
    (hspE : entry0.space = some .storage) (hcod : entry0.codec = none)
    (hpinE : P.types[entry0.entryTy]?.map (·.pinned) = some none)
    (hn0CR2 : n0 ≤ cR2) (hobjN0 : ∀ e' ∈ G.objs, e'.cell < n0)
    (hcapSpF : hasCapTargetDS P b vSpF = true) (hnf : NoFlags b)
    (hbNS : f.block? bidNewShort = some bNewShort) (hbNSP : bNewShort.phis = [])
    (hbNSB : bNewShort.body = [⟨[(vShortPw, .int 256)], .base (.call pwU [.var vSliceObj, .imm 256 0])⟩])
    (hbNST : bNewShort.term = .base (.jump bidShortMid))
    (hndNsU : [vSlot, vSliceObj, vOldWords, vNewLen, vShortPw].Nodup)
    (hskipShort : skipEmptyJumps f 8 bidNewShort bidShortMid = some (prevShort, bidShortStore))
    (hbSS : f.block? bidShortStore = some bShortStore) (hbSSP : bShortStore.phis = [])
    (hbSSB : bShortStore.body =
      [⟨[(vMul2S, .int 256)], .base (.bin .mul (.var vNewLen) (.imm 256 2))⟩,
       ⟨[(vWordS, .int 256)], .base (.bin .or (.var vShortPw) (.var vMul2S))⟩,
       ⟨[], .base (.evm .sstore [.var vSlot, .var vWordS])⟩])
    (hbSST : bShortStore.term = .base (.jump bidTailJoin))
    (hndSsU : [vSlot, vOldWords, vNewLen, vShortPw, vMul2S, vWordS].Nodup)
    (hbTJ : f.block? bidTailJoin = some bTailJoin)
    (hbTJP : bTailJoin.phis = [⟨vStartClear, .int 256, [(.imm 256 0, bidShortStore), (.var vNewWords, prevLongExit)]⟩] ∨
             bTailJoin.phis = [⟨vStartClear, .int 256, [(.var vNewWords, prevLongExit), (.imm 256 0, bidShortStore)]⟩])
    (hbTJB : bTailJoin.body = []) (hbTJT : bTailJoin.term = .base (.jump bidClearLoop))
    (hprevSLNe : bidShortStore ≠ prevLongExit) (hndTJ : [vSlot, vOldWords, vStartClear].Nodup)
    (hbCL : f.block? bidClearLoop = some bClearLoop)
    (hbCLP : bClearLoop.phis = [⟨vIdxC, .int 256, [(.var vStartClear, bidTailJoin), (.var vNextCPhi, bidClearBody)]⟩])
    (hbCLB : bClearLoop.body = [⟨[(vC, .int 1)], .base (.cmp .lt (.var vIdxC) (.var vOldWords))⟩])
    (hbCLT : bClearLoop.term = .base (.br (.var vC) bidClearBody bidClearDone))
    (hbidClNe : bidTailJoin ≠ bidClearBody)
    (hndClU : [vSlot, vOldWords, vStartClear, vIdxC, vC].Nodup)
    (hbCB : f.block? bidClearBody = some bClearBody) (hbCBP : bClearBody.phis = [])
    (hbCBB : bClearBody.body =
      [⟨[(vLocC, locTy)], .base (.call locU [.var vSlot, .var vSlot, .var vIdxC])⟩,
       ⟨[(vSlotIC, .int 256)], .extractConst (.var vLocC) 0⟩,
       ⟨[], .base (.evm .sstore [.var vSlotIC, .imm 256 0])⟩,
       ⟨[(vNextCPhi, .int 256)], .base (.bin .add (.var vIdxC) (.imm 256 1))⟩])
    (hbCBT : bClearBody.term = .base (.jump bidClearLoop))
    (hndCbU : [vSlot, vOldWords, vIdxC, vLocC, vSlotIC, vNextCPhi].Nodup)
    (hbCD : f.block? bidClearDone = some bClearDone)
    (hbCDP : bClearDone.phis = []) (hbCDB : bClearDone.body = []) (hbCDT : bClearDone.term = .base (.ret []))
    (hnb4 : b.blocks[4]? = some nb4) (hnb6 : b.blocks[6]? = some nb6)
    (hnb10 : b.blocks[10]? = some nb10) (hnb11 : b.blocks[11]? = some nb11) (hnb12 : b.blocks[12]? = some nb12)
    (hp6 : nb6.params = #[]) (hp10 : nb10.params = #[]) (hp11 : nb11.params = #[]) (hp12 : nb12.params = #[])
    (htuNewLen : isU256Val P b vNewLenN = true)
    (hss4 : nb4.statements.toList =
      [⟨sid4_0, .define v0_4 (.const c0_4)⟩, ⟨sid4_1, .define vMS4 (.makeView plSp4 .read)⟩,
       ⟨sid4_2, .define vPw4 (.call csP4 pwN aP4 eP4)⟩, ⟨sid4_3, .end vSp⟩,
       ⟨sid4_4, .define v2_4 (.const c2_4)⟩, ⟨sid4_5, .define vMul4 (.binary (.mul .wrapping) l4_1 r4_1)⟩,
       ⟨sid4_6, .define vOr4 (.binary .bitOr l4_2 r4_2)⟩, ⟨sid4_7, .store plS0_4 svOr4⟩,
       ⟨sid4_8, .define vU0_4 (.const cu0_4)⟩, ⟨sid4_9, .define vU1_4 (.forward fu0_4)⟩])
    (htm4 : nb4.terminator = .goto t6_4)
    (hv04Lt : v0_4 < b.values.size) (hvMS4Lt : vMS4 < b.values.size) (hvPw4Lt : vPw4 < b.values.size)
    (hv24Lt : v2_4 < b.values.size) (hvMul4Lt : vMul4 < b.values.size) (hvOr4Lt : vOr4 < b.values.size)
    (hvU04Lt : vU0_4 < b.values.size) (hvU14Lt : vU1_4 < b.values.size)
    (hnd4N : [0, vSp, vSpF, vOldW, vNewLenN, v0_4, vMS4, vPw4, v2_4, vMul4, vOr4, vU0_4, vU1_4].Nodup)
    (htuPw4 : isU256Val P b vPw4 = true)
    (hc04 : sconstInt? P c0_4 = some 0) (hplSp4 : plSp4.base = .capabilityTarget vSpF ∧ plSp4.path = #[])
    (haP4 : callArgsIs aP4 eP4 [vMS4, v0_4] = true)
    (hc24 : sconstInt? P c2_4 = some 2) (hl41V : l4_1.value = vNewLenN) (hr41V : r4_1.value = v2_4)
    (hl42V : l4_2.value = vPw4) (hr42V : r4_2.value = vMul4)
    (hplS04B : plS0_4.base = .capabilityTarget 0) (hplS04P : plS0_4.path.toList = [.field 0, .field 0])
    (hplS04Ty : isIntTy P plS0_4.ty 256 false = true) (hsvOr4V : svOr4.value = vOr4)
    (hcu04 : sconstUnitIs cu0_4 = true) (hfu04V : fu0_4.value = vU0_4) (ht64B : t6_4.block = 6) (ht64A : t6_4.args = #[])
    (hss6 : nb6.statements.toList = [⟨sid6_0, .define vSc6 (.load plR0_6 md6)⟩, ⟨sid6_1, .define vScF6 (.forward fSc6)⟩, ⟨sid6_2, .store plR2_6 svSc6⟩])
    (htm6 : nb6.terminator = .goto t10_6)
    (hvSc6Lt : vSc6 < b.values.size) (hvScF6Lt : vScF6 < b.values.size) (hnd6N : [0, vOldW, vSc6, vScF6].Nodup)
    (hplR0_6 : plR0_6.base = .root 0 ∧ plR0_6.path = #[]) (hfSc6V : fSc6.value = vSc6)
    (hplR2_6 : plR2_6.base = .root 2 ∧ plR2_6.path = #[]) (hsvSc6V : svSc6.value = vScF6) (ht10_6B : t10_6.block = 10) (ht10_6A : t10_6.args = #[])
    (hss10 : nb10.statements.toList = [⟨sid10_0, .define vI10 (.load plR2_10 md10)⟩, ⟨sid10_1, .define vIF10 (.forward fI10)⟩, ⟨sid10_2, .define vLt10 (.binary (.comp .lt) l10 r10)⟩])
    (htm10 : nb10.terminator = .branch cnd10 t11 t12)
    (hvI10Lt : vI10 < b.values.size) (hvIF10Lt : vIF10 < b.values.size) (hvLt10Lt : vLt10 < b.values.size)
    (hnd10N : [0, vOldW, vI10, vIF10, vLt10].Nodup) (htuIF10 : isU256Val P b vIF10 = true)
    (hplR2_10 : plR2_10.base = .root 2 ∧ plR2_10.path = #[]) (hfI10V : fI10.value = vI10)
    (hl10V : l10.value = vIF10) (hr10V : r10.value = vOldW) (hcnd10V : cnd10.value = vLt10)
    (ht11B : t11.block = 11) (ht11A : t11.args = #[]) (ht12B : t12.block = 12) (ht12A : t12.args = #[])
    (hss11 : nb11.statements.toList =
      [⟨sid11_0, .define v0_11 (.const c0_11)⟩, ⟨sid11_1, .define vKey11 (.load plR2a_11 md11a)⟩,
       ⟨sid11_2, .store plEnt11 sv0_11⟩, ⟨sid11_3, .define vU0_11 (.const cu0_11)⟩,
       ⟨sid11_4, .define v1_11 (.const c1_11)⟩, ⟨sid11_5, .define vI1_11 (.load plR2b_11 md11b)⟩,
       ⟨sid11_6, .define vNxt11 (.binary (.add .wrapping) l11 r11)⟩, ⟨sid11_7, .define vNxtF11 (.forward fNxt11)⟩,
       ⟨sid11_8, .store plR2c_11 svNxt11⟩, ⟨sid11_9, .define vU1_11 (.const cu1_11)⟩])
    (htm11 : nb11.terminator = .goto t10_11)
    (hv011Lt : v0_11 < b.values.size) (hvKey11Lt : vKey11 < b.values.size) (hvU011Lt : vU0_11 < b.values.size)
    (hv111Lt : v1_11 < b.values.size) (hvI111Lt : vI1_11 < b.values.size) (hvNxt11Lt : vNxt11 < b.values.size)
    (hvNxtF11Lt : vNxtF11 < b.values.size) (hvU111Lt : vU1_11 < b.values.size)
    (hnd11N : [0, vOldW, v0_11, vKey11, vU0_11, v1_11, vI1_11, vNxt11, vNxtF11, vU1_11].Nodup)
    (htuI111 : isU256Val P b vI1_11 = true) (hc0_11 : sconstInt? P c0_11 = some 0)
    (hplR2a_11 : plR2a_11.base = .root 2 ∧ plR2a_11.path = #[])
    (hplEnt11B : plEnt11.base = .capabilityTarget 0) (hplEnt11P : plEnt11.path.toList = [.field 0, .entry vKey11])
    (hplEnt11Ty : isIntTy P plEnt11.ty 256 false = true) (hsv0_11V : sv0_11.value = v0_11)
    (hcu0_11 : sconstUnitIs cu0_11 = true) (hc1_11 : sconstInt? P c1_11 = some 1)
    (hplR2b_11 : plR2b_11.base = .root 2 ∧ plR2b_11.path = #[])
    (hl11V : l11.value = vI1_11) (hr11V : r11.value = v1_11) (hfNxt11V : fNxt11.value = vNxt11)
    (hplR2c_11 : plR2c_11.base = .root 2 ∧ plR2c_11.path = #[]) (hsvNxt11V : svNxt11.value = vNxtF11)
    (hcu1_11 : sconstUnitIs cu1_11 = true) (ht10_11B : t10_11.block = 10) (ht10_11A : t10_11.args = #[])
    (hss12 : nb12.statements.toList = [⟨sid12_0, .define vU0_12 (.const cu0_12)⟩])
    (htm12 : nb12.terminator = .return none)
    (hvU012Lt : vU0_12 < b.values.size) (hcu0_12 : sconstUnitIs cu0_12 = true)
    (hpwOk : payloadWordOk P S.module pwU pwN = true)
    (hlocOk : payloadLocateOk P S.module locU entry0.locate = true)
    (hslide : ∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
      cEnd.pending = some ⟨.slide, #[]⟩ → NoFlags cEnd.body →
      (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
      Steps P (specHost regionLen creations) I ⟨suspSpan :: cEnd :: restE⟩ sE wE
        ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE)
    (hrelS3 : StRel G s3 w st2) (hckS3 : CellsKeep n0 s0 s3 G G)
    (hobj2 : ObjBlock st2 objBlk 64)
    (hwrObj0 : (st2.cellsAt objBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hwrObj1 : (st2.cellsAt objBlk 32 32).all Fe.Sonatina.H.MByte.written = true)
    (hldObj0 : st2.load objBlk 0 (.int 256) = some (.ptr e.block baseOff))
    (hldObj1 : st2.load objBlk 32 (.int 256) = some (.int 256 len))
    (hcR0_3 : s3.cells[cR0]? = some (some (.int 0)))
    (hcR2Lt3 : cR2 < s3.cells.size)
    (hcSl3 : s3.cells[cSl]? = some (some (.agg #[.ptr (e.addr + baseOff), .int len])))
    (hNS0_slot : envNS0[vSlot]? = some (.int 256 slot))
    (hNS0_obj : envNS0[vSliceObj]? = some (.ptr objBlk 0))
    (hNS0_ow : envNS0[vOldWords]? = some (.int 256 oldWords))
    (hNS0_nl : envNS0[vNewLen]? = some (.int 256 len))
    (hblksNS : ExecBlocks S I f envNS0 (some bidOldJoin) bidNewShort st2 o)
    (h40F : fr4_0.func = gN) (h40B : fr4_0.body = b) (h40Blk : fr4_0.block = 4) (h40St : fr4_0.stmt = 0)
    (h40W : fr4_0.work = []) (h40Pend : fr4_0.pending = none) (h40Sz : fr4_0.env.size = b.values.size)
    (h40SessEq : fr4_0.sessions = #[(vSp, suspSpan, #[])]) (h40BorEq : fr4_0.borrows = #[])
    (h40_r0 : fr4_0.roots[0]? = some (some (.cell cR0 [])))
    (h40_r2 : fr4_0.roots[2]? = some (some (.cell cR2 [])))
    (h40_0 : fr4_0.env[0]? = some (some (.ref (.host .storage slot none))))
    (h40_spF : fr4_0.env[vSpF]? = some (some (.ref (.cell cSl []))))
    (h40_ow : fr4_0.env[vOldW]? = some (some (.int oldWords)))
    (h40_nl : fr4_0.env[vNewLenN]? = some (some (.int len))) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ s' w' frRet,
        CellsKeep n0 s0 s' G G ∧
        Steps P (specHost regionLen creations) I ⟨fr4_0 :: rest⟩ s3 w ⟨frRet :: rest⟩ s' w' ∧
        AtReturn frRet unitValue ∧ vals = [] ∧ StRel G s' w' hs') ∧
    (∀ out, o = .halt out →
      ∃ m s' w' e',
        Steps P (specHost regionLen creations) I ⟨fr4_0 :: rest⟩ s3 w m s' w' ∧
        StepExits P (specHost regionLen creations) I m s' w' e' ∧
        OutMatches out e') := by
  let pw0 := payloadWordVal w (e.addr + baseOff) len 0
  obtain ⟨fr4_4, hpw0Lt, hblksSS, hPre44, h44F, h44B, h44Blk, h44St, h44W, h44Pend, h44Sz,
    h44SessEq, h44BorEq, h44_r0, h44_r2, h44_0, h44_ow, h44_nl, h44_pw⟩ :=
    dynStringStore_shortPrefix (_vSlot := vSlot) (_vOldWords := vOldWords) (_vNewLen := vNewLen)
      he hfit hwrE hbaseOff hroots0 hrt0Slot hroots2 hrt2Slot hcapSpF hnf
      hbNS hbNSP hbNSB hbNST hskipShort hnb4 hss4 hv04Lt hvMS4Lt hvPw4Lt hnd4N hc04 hplSp4 haP4
      hpwOk hslide hrelS3 hobj2 hwrObj0 hwrObj1 hldObj0 hldObj1 hcSl3 hNS0_obj hblksNS
      h40F h40B h40Blk h40St h40W h40Pend h40Sz h40SessEq h40BorEq h40_r0 h40_r2 h40_0 h40_spF h40_ow h40_nl
  obtain ⟨boSS, hbmSS, hresSS⟩ := hblocks_step_body hbSS hbSSP hblksSS
  rw [hbSSB] at hbmSS
  -- U: bShortStore[0..1]: len*2, pw0 | (len*2)
  have hmul2Lt : len * 2 < 2 ^ 256 := by omega
  have hmul2W := wrap_mul_lt_ds hmul2Lt
  have horLt : (pw0 ||| (len * 2)) < 2 ^ 256 := Nat.or_lt_two_pow hpw0Lt hmul2Lt
  obtain ⟨envSS1, hbvSS1, hbmSS1⟩ := hbody_step_ok_ds (vals := [.int 256 (len * 2)]) (st1 := st2) hbmSS (by
    show stepInst S.ctx I (envNS0.insert vShortPw (.int 256 pw0)) st2 _ = _
    simp only [stepInst, evalOp, env_get_ne (nodup_ne_ds hndNsU (i := 4) (j := 3) rfl rfl (by decide)),
      hNS0_nl, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hmul2W, ↓reduceIte]; rfl)
  have henvSS1 := bindVals_one_eq hbvSS1; subst henvSS1
  obtain ⟨envSS2, hbvSS2, hbmSS2⟩ := hbody_step_ok_ds (vals := [.int 256 (pw0 ||| (len * 2))]) (st1 := st2) hbmSS1 (by
    simp only [stepInst, evalOp, env_get_ne (nodup_ne_ds hndSsU (i := 4) (j := 3) rfl rfl (by decide)),
      Std.TreeMap.getElem?_insert_self,
      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, ↓reduceIte]; rfl)
  have henvSS2 := bindVals_one_eq hbvSS2; subst henvSS2
  have hSt4 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid4_0, .define v0_4 (.const c0_4)⟩, ⟨sid4_1, .define vMS4 (.makeView plSp4 .read)⟩,
        ⟨sid4_2, .define vPw4 (.call csP4 pwN aP4 eP4)⟩, ⟨sid4_3, .end vSp⟩,
        ⟨sid4_4, .define v2_4 (.const c2_4)⟩, ⟨sid4_5, .define vMul4 (.binary (.mul .wrapping) l4_1 r4_1)⟩,
        ⟨sid4_6, .define vOr4 (.binary .bitOr l4_2 r4_2)⟩, ⟨sid4_7, .store plS0_4 svOr4⟩,
        ⟨sid4_8, .define vU0_4 (.const cu0_4)⟩, ⟨sid4_9, .define vU1_4 (.forward fu0_4)⟩][k]? = some st_k) →
      nb4.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss4]; exact hk
  have hSt4End : nb4.statements[10]? = none := by rw [← Array.getElem?_toList, hss4]; rfl
  -- nb4[4..6]: 2, len*2, pw0 | (len*2)
  have hN4_4 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr4_4) (rest := rest) (s := s3) (w := w)
    ⟨h44B ▸ hnf, by rw [h44B, h44Blk]; exact hnb4, by rw [h44St]; exact hSt4 4 _ rfl, h44W⟩
    hc24 (by decide) (by rw [h44Sz]; exact hv24Lt)
  let fr4_5 := (fr4_4.setVal v2_4 (.int 2)).succ
  have hN4_5 := step_define_u256_mulWrap_le_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr4_5) (rest := rest) (s := s3) (w := w)
    ⟨h44B ▸ hnf, by show fr4_4.body.blocks[fr4_4.block]? = _; rw [h44B, h44Blk]; exact hnb4,
     by show nb4.statements[fr4_4.stmt + 1]? = _; rw [h44St]; exact hSt4 5 _ rfl, rfl⟩
    (by rw [hl41V, succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 4) (j := 8) rfl rfl (by decide))]; exact h44_nl)
    (by rw [hr41V]; exact succ_setVal_env_self (fr := fr4_4) (by rw [h44Sz]; exact hv24Lt))
    (by show isU256Val P fr4_4.body l4_1.value = true; rw [h44B, hl41V]; exact htuNewLen)
    hmul2Lt (by rw [succ_setVal_env_size, h44Sz]; exact hvMul4Lt)
  let fr4_6 := (fr4_5.setVal vMul4 (.int ((len * 2 : Nat) : Int))).succ
  have hN4_6 := step_define_u256_bitOr_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr4_6) (rest := rest) (s := s3) (w := w)
    ⟨h44B ▸ hnf, by show fr4_4.body.blocks[fr4_4.block]? = _; rw [h44B, h44Blk]; exact hnb4,
     by show nb4.statements[fr4_4.stmt + 1 + 1]? = _; rw [h44St]; exact hSt4 6 _ rfl, rfl⟩
    (by rw [hl42V, succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 7) (j := 9) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 7) (j := 8) rfl rfl (by decide))]; exact h44_pw)
    (by rw [hr42V]; exact succ_setVal_env_self (fr := fr4_5) (by rw [succ_setVal_env_size, h44Sz]; exact hvMul4Lt))
    (by show isU256Val P fr4_4.body l4_2.value = true; rw [h44B, hl42V]; exact htuPw4)
    hpw0Lt hmul2Lt (by rw [succ_setVal_env_size, succ_setVal_env_size, h44Sz]; exact hvOr4Lt)
  let fr4_7 := (fr4_6.setVal vOr4 (.int (pw0 ||| (len * 2)))).succ
  have hPre47 : Steps P (specHost regionLen creations) I ⟨fr4_0 :: rest⟩ s3 w ⟨fr4_7 :: rest⟩ s3 w :=
    hPre44.trans (.step hN4_4 (.step hN4_5 (.single hN4_6)))
  -- SSTORE on head slot: case split on I.perm!
  have hSstoreU := stepInst_sstore_ops (c := S.ctx) (I := I) (st := st2)
    (env := ((envNS0.insert vShortPw (.int 256 pw0)).insert vMul2S (.int 256 (len * 2))).insert vWordS (.int 256 (pw0 ||| (len * 2))))
    (o0 := .var vSlot) (o1 := .var vWordS) (a := slot) (y := pw0 ||| (len * 2))
    (by simp only [evalOp,
          env_get_ne (nodup_ne_ds hndSsU (i := 5) (j := 0) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndSsU (i := 4) (j := 0) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndSsU (i := 3) (j := 0) rfl rfl (by decide))]; exact hNS0_slot)
    (by simp only [evalOp, Std.TreeMap.getElem?_insert_self])
  have hN4_7 := steps_store_solStringHead (regionLen := regionLen) (creations := creations) (I := I) (h44B ▸ info)
    (fr := fr4_7) (blk := nb4) (rest := rest) (s := s3) (w := w) (slot := slot) (val := pw0 ||| (len * 2))
    ⟨h44B ▸ hnf, by show fr4_4.body.blocks[fr4_4.block]? = _; rw [h44B, h44Blk]; exact hnb4,
     by show nb4.statements[fr4_4.stmt + 1 + 1 + 1]? = _; rw [h44St]; exact hSt4 7 _ rfl, rfl⟩
    hplS04B hplS04P hplS04Ty
    (by rw [succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 0) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 0) (j := 9) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 0) (j := 8) rfl rfl (by decide))]; exact h44_0)
    (by rw [hsvOr4V]; exact succ_setVal_env_self (fr := fr4_6) (by rw [succ_setVal_env_size, succ_setVal_env_size, h44Sz]; exact hvOr4Lt))
    horLt
  cases hperm : I.perm with
  | false =>
    rw [hperm] at hSstoreU; simp only [Bool.false_eq_true, ↓reduceIte] at hSstoreU
    have hboStat : boSS = .halt (.ends (.error .static)) := by
      cases hbmSS2 with
      | step hi _ _ => rw [hSstoreU] at hi; cases hi
      | exit hi => rw [hSstoreU] at hi; cases hi; rfl
      | ub hi => rw [hSstoreU] at hi; cases hi
      | alloca hsi _ _ _ _ _ => cases hsi
      | objAlloc hsi _ _ _ _ _ => cases hsi
      | malloc hsi _ _ _ _ _ _ _ => cases hsi
      | exhausted hsi _ _ _ => cases hsi
      | call hsi _ _ _ _ => cases hsi
      | callHalt hsi _ _ => cases hsi
    rw [hboStat] at hresSS
    refine ⟨fun _ _ h => (by rw [hresSS] at h; cases h), fun out' h => ?_⟩
    rw [hresSS] at h; cases h
    obtain ⟨m, hstM, hExM⟩ := hN4_7.2 hperm
    exact ⟨m, s3, w, .static, hPre47.trans hstM, hExM, .static, rfl, .static⟩
  | true =>
    rw [hperm] at hSstoreU; simp only [↓reduceIte] at hSstoreU
    let st3 : Fe.Sonatina.H.State :=
      { st2 with world := { st2.world with accounts := storeWord I.codeOwner st2.world.accounts (UInt256.ofNat slot) (UInt256.ofNat (pw0 ||| (len * 2))) } }
    obtain ⟨envSS3, hbvSS3, hbmSS3⟩ := hbody_step_ok_ds (vals := []) (st1 := st3) hbmSS2 hSstoreU
    have henvSS3 : envSS3 = ((envNS0.insert vShortPw (.int 256 pw0)).insert vMul2S (.int 256 (len * 2))).insert vWordS (.int 256 (pw0 ||| (len * 2))) := by
      simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil,
        Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at hbvSS3
      exact hbvSS3.symm
    subst henvSS3
    have hboSS := hbody_nil_eq hbmSS3; subst hboSS; dsimp only at hresSS
    have hblksTJ := hblocks_jump_next_ds hbSST hresSS
    let w1 : World := stored I w slot (pw0 ||| (len * 2))
    have hrelW1 : StRel G s3 w1 st3 := stRel_sstore_ds hrelS3
    let fr4_8 := fr4_7.succ
    have hN4_8 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr4_8) (rest := rest) (s := s3) (w := w1)
      ⟨h44B ▸ hnf, by show fr4_4.body.blocks[fr4_4.block]? = _; rw [h44B, h44Blk]; exact hnb4,
       by show nb4.statements[fr4_4.stmt + 1 + 1 + 1 + 1]? = _; rw [h44St]; exact hSt4 8 _ rfl, rfl⟩
      hcu04 (by rw [show fr4_8.env.size = fr4_7.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h44Sz]; exact hvU04Lt)
    let fr4_9 := (fr4_8.setVal vU0_4 unitValue).succ
    have hN4_9 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr4_9) (rest := rest) (s := s3) (w := w1)
      ⟨h44B ▸ hnf, by show fr4_4.body.blocks[fr4_4.block]? = _; rw [h44B, h44Blk]; exact hnb4,
       by show nb4.statements[fr4_4.stmt + 1 + 1 + 1 + 1 + 1]? = _; rw [h44St]; exact hSt4 9 _ rfl, rfl⟩
      (by rw [hfu04V]; exact succ_setVal_env_self (fr := fr4_8) (by rw [show fr4_8.env.size = fr4_7.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h44Sz]; exact hvU04Lt))
      (by rw [succ_setVal_env_size, show fr4_8.env.size = fr4_7.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h44Sz]; exact hvU14Lt)
    let fr4_10 := (fr4_9.setVal vU1_4 unitValue).succ
    have hG6 : StepTo P (specHost regionLen creations) I ⟨fr4_10 :: rest⟩ s3 w1
        ⟨{ fr4_10 with block := 6, stmt := 0, work := [] } :: rest⟩ s3 w1 := by
      have h := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr4_10) (blk := nb4) (tgtBlk := nb6) (tgt := t6_4)
        (rest := rest) (s := s3) (w := w1)
        (h44B ▸ hnf) (by show fr4_4.body.blocks[fr4_4.block]? = _; rw [h44B, h44Blk]; exact hnb4)
        (by show nb4.statements[fr4_4.stmt + 1 + 1 + 1 + 1 + 1 + 1]? = none; rw [h44St]; exact hSt4End) rfl htm4
        (by show fr4_4.body.blocks[t6_4.block]? = some nb6; rw [h44B, ht64B]; exact hnb6) hp6 ht64A
      simpa [ht64B] using h
    let fr6_raw : Frame := { fr4_10 with block := 6, stmt := 0, work := [] }
    obtain ⟨fr6, hfr6Eq, _, h6B, h6Blk, h6St, h6W, h6Pend, h6Rts, h6Sz, h6Env, h6Sess, h6Bor, _⟩ :=
      frame_seal_ds (fr := fr6_raw) (f := gN) (b := b) (blk := 6) (st := 0) (rs := fr6_raw.roots) (n := b.values.size)
        h44F h44B rfl rfl rfl h44Pend rfl
        (by change fr4_10.env.size = b.values.size; simp only [fr4_10, fr4_9, fr4_8, fr4_7, fr4_6, fr4_5, succ_setVal_env_size, show fr4_8.env.size = fr4_7.env.size from rfl, h44Sz])
    have h6SessEq : fr6.sessions = #[] := by rw [h6Sess]; exact h44SessEq
    have h6BorEq : fr6.borrows = #[] := by rw [h6Bor]; exact h44BorEq
    have h6_r0 : fr6.roots[0]? = some (some (.cell cR0 [])) := by
      rw [h6Rts]; show fr4_10.roots[0]? = _
      have h1 : fr4_7.roots[0]? = some (some (.cell cR0 [])) :=
        succ_setVal_rootK_ds (h44B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h44B ▸ hroots0) hrt0Slot
          (succ_setVal_rootK_ds (h44B ▸ hroots0) hrt0Slot h44_r0))
      have h2 : fr4_8.roots[0]? = some (some (.cell cR0 [])) := h1
      exact succ_setVal_rootK_ds (h44B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h44B ▸ hroots0) hrt0Slot h2)
    have h6_r2 : fr6.roots[2]? = some (some (.cell cR2 [])) := by
      rw [h6Rts]; show fr4_10.roots[2]? = _
      have h1 : fr4_7.roots[2]? = some (some (.cell cR2 [])) :=
        succ_setVal_rootK_ds (h44B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h44B ▸ hroots2) hrt2Slot
          (succ_setVal_rootK_ds (h44B ▸ hroots2) hrt2Slot h44_r2))
      have h2 : fr4_8.roots[2]? = some (some (.cell cR2 [])) := h1
      exact succ_setVal_rootK_ds (h44B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h44B ▸ hroots2) hrt2Slot h2)
    have h6_0 : fr6.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h6Env]; show fr4_10.env[0]? = _
      rw [succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 0) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 0) (j := 11) rfl rfl (by decide)),
        show fr4_8.env = fr4_7.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 0) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 0) (j := 9) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 0) (j := 8) rfl rfl (by decide))]; exact h44_0
    have h6_ow : fr6.env[vOldW]? = some (some (.int oldWords)) := by
      rw [h6Env]; show fr4_10.env[vOldW]? = _
      rw [succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 3) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 3) (j := 11) rfl rfl (by decide)),
        show fr4_8.env = fr4_7.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 3) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 3) (j := 9) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd4N (i := 3) (j := 8) rfl rfl (by decide))]; exact h44_ow
    obtain ⟨s', w', st', frRet, hoRet, hrel', hck', hStepsTail, hRet⟩ :=
      dynStringStore_tailJoin_clear (rest := rest) (startClear := 0) (vNewWords := vNewWords) (fr6 := fr6)
        info hperm hslot hOW hroots0 hroots2 hrt2Slot hent hspE hcod hpinE hn0CR2 hobjN0 hnf
        hbTJ hbTJP hbTJB hbTJT hprevSLNe hndTJ (.inl ⟨rfl, rfl⟩)
        (by simp only [evalOp,
              env_get_ne (nodup_ne_ds hndSsU (i := 5) (j := 0) rfl rfl (by decide)),
              env_get_ne (nodup_ne_ds hndSsU (i := 4) (j := 0) rfl rfl (by decide)),
              env_get_ne (nodup_ne_ds hndSsU (i := 3) (j := 0) rfl rfl (by decide))]; exact hNS0_slot)
        (by simp only [evalOp,
              env_get_ne (nodup_ne_ds hndSsU (i := 5) (j := 1) rfl rfl (by decide)),
              env_get_ne (nodup_ne_ds hndSsU (i := 4) (j := 1) rfl rfl (by decide)),
              env_get_ne (nodup_ne_ds hndSsU (i := 3) (j := 1) rfl rfl (by decide))]; exact hNS0_ow)
        hbCL hbCLP hbCLB hbCLT hbidClNe hndClU hbCB hbCBP hbCBB hbCBT hndCbU hbCD hbCDP hbCDB hbCDT
        hnb6 hnb10 hnb11 hnb12 hp10 hp11 hp12
        hss6 htm6 hvSc6Lt hvScF6Lt hnd6N hplR0_6 hfSc6V hplR2_6 hsvSc6V ht10_6B ht10_6A
        hss10 htm10 hvI10Lt hvIF10Lt hvLt10Lt hnd10N htuIF10 hplR2_10 hfI10V hl10V hr10V hcnd10V ht11B ht11A ht12B ht12A
        hss11 htm11 hv011Lt hvKey11Lt hvU011Lt hv111Lt hvI111Lt hvNxt11Lt hvNxtF11Lt hvU111Lt hnd11N htuI111
        hc0_11 hplR2a_11 hplEnt11B hplEnt11P hplEnt11Ty hsv0_11V hcu0_11 hc1_11 hplR2b_11 hl11V hr11V hfNxt11V
        hplR2c_11 hsvNxt11V hcu1_11 ht10_11B ht10_11A hss12 htm12 hvU012Lt hcu0_12 hlocOk
        hrelW1 hckS3 hcR0_3 hcR2Lt3
        h6B h6Blk h6St h6W h6Pend h6Sz h6SessEq h6BorEq h6_r0 h6_r2 h6_0 h6_ow hblksTJ
    subst hoRet
    refine ⟨fun vals hs' heq => ?_, fun _ heq => (by cases heq)⟩
    cases heq
    have hG6' : StepTo P (specHost regionLen creations) I ⟨fr4_10 :: rest⟩ s3 w1 ⟨fr6 :: rest⟩ s3 w1 := by
      rw [← hfr6Eq]; exact hG6
    exact ⟨s', w', frRet, hck',
      hPre47.trans ((hN4_7.1 hperm).trans (.step hN4_8 (.step hN4_9 (.step hG6' hStepsTail)))),
      hRet, rfl, hrel'⟩

/-- Executes the long branch (`32 ≤ len`): `bNewLong`/`longLoop`/`nb5`/`nb7..nb9`,
    followed by `dynStringStore_tailJoin_clear` when `I.perm = true`. -/
private theorem dynStringStore_longBranch {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {gN : FuncId} {b : Body} {entry0 : EntryLocate} {payTy : TypeId}
    {slot oldWords len baseOff objBlk : Nat} {e : HeapEntry}
    {vSlot vSliceObj vOldWords vNewLen vMul2L vHdrL vNewWords
     vIdxL vNextLPhi vCL vOffL vPwL vLocL vSlotIL vStartClear vIdxC vNextCPhi vLocC vSlotIC vC : Nat}
    {locTypL locTy : Fe.Sonatina.Ty}
    {pwU wcU locU : String} {pwN wcN : FuncId}
    {bidOldJoin bidShortStore bidNewLong bidLongLoop bidLongBody bidLongExit prevLongExit bidTailJoin
     bidClearLoop bidClearBody bidClearDone : Nat}
    {bNewLong bLongLoop bLongBody bTailJoin bClearLoop bClearBody bClearDone : HBlock}
    {nb5 nb6 nb7 nb8 nb9 nb10 nb11 nb12 : Block}
    {vSp vSpF vOldW vNewLenN : ValueId}
    {sid5_0 sid5_1 sid5_2 sid5_3 sid5_4 sid5_5 sid5_6 sid5_7 sid5_8 sid5_9 sid5_10 sid5_11 sid5_12 : Nat}
    {v2_5 vMul5 v1_5 vHdr5 vU0_5 vNw5 vNwF5 vU1_5 v0_5 v0F_5 : ValueId}
    {c2_5 c1_5 cu0_5 cu1_5 c0_5 : SConst} {plS0_5 plR0_5 plR1_5 : Fe.IR.Place}
    {l5_1 r5_1 l5_2 r5_2 svHdr5 fNw5 svNw5 f0_5 sv0_5 : Fe.IR.Operand}
    {csW5 : String} {aW5 : Array Fe.IR.Operand} {eW5 : Array Fe.IR.EffectArg} {t7_5 : Fe.IR.Successor}
    {sid6_0 sid6_1 sid6_2 : Nat} {vSc6 vScF6 : ValueId}
    {plR0_6 plR2_6 : Fe.IR.Place} {md6 : ReadMode} {fSc6 svSc6 : Fe.IR.Operand} {t10_6 : Fe.IR.Successor}
    {sid7_0 sid7_1 sid7_2 sid7_3 : Nat} {vI7 vIF7 vNw7 vLt7 : ValueId}
    {plR1_7 plR0_7 : Fe.IR.Place} {md7a md7b : ReadMode} {fI7 l7 r7 cnd7 : Fe.IR.Operand} {t8 t9 : Fe.IR.Successor}
    {sid8_0 sid8_1 sid8_2 sid8_3 sid8_4 sid8_5 sid8_6 sid8_7 sid8_8 sid8_9 sid8_10 sid8_11 sid8_12 sid8_13 sid8_14 : Nat}
    {vI0_8 vIF0_8 v32_8 vOff_8 vMS_8 vPw_8 vKey_8 vU0_8 v1_8 vI1_8 vNxt_8 vNxtF_8 vU1_8 : ValueId}
    {c32_8 cu0_8 c1_8 cu1_8 : SConst}
    {plR1a_8 plSp_8 plR1b_8 plEnt_8 plR1c_8 plR1d_8 : Fe.IR.Place} {md8a md8b md8c : ReadMode}
    {fI0_8 l8_1 r8_1 svPw_8 l8_2 r8_2 fNxt_8 svNxt_8 : Fe.IR.Operand}
    {csPw_8 : String} {aPw_8 : Array Fe.IR.Operand} {ePw_8 : Array Fe.IR.EffectArg} {t7_8 : Fe.IR.Successor}
    {sid9_0 sid9_1 sid9_2 : Nat} {vU0_9 vU1_9 : ValueId} {cu0_9 : SConst} {fu0_9 : Fe.IR.Operand} {t6_9 : Fe.IR.Successor}
    {sid10_0 sid10_1 sid10_2 : Nat} {vI10 vIF10 vLt10 : ValueId}
    {plR2_10 : Fe.IR.Place} {md10 : ReadMode} {fI10 l10 r10 cnd10 : Fe.IR.Operand} {t11 t12 : Fe.IR.Successor}
    {sid11_0 sid11_1 sid11_2 sid11_3 sid11_4 sid11_5 sid11_6 sid11_7 sid11_8 sid11_9 : Nat}
    {v0_11 vKey11 vU0_11 v1_11 vI1_11 vNxt11 vNxtF11 vU1_11 : ValueId}
    {c0_11 cu0_11 c1_11 cu1_11 : SConst}
    {plR2a_11 plEnt11 plR2b_11 plR2c_11 : Fe.IR.Place} {md11a md11b : ReadMode}
    {sv0_11 l11 r11 fNxt11 svNxt11 : Fe.IR.Operand} {t10_11 : Fe.IR.Successor}
    {sid12_0 : Nat} {vU0_12 : ValueId} {cu0_12 : SConst}
    {rt0 rt1 rt2 : RootInfo} {cR0 cR1 cR2 cSl n0 : Nat} {G : W} {s0 s3 : InterpState} {w : World}
    {st2 : Fe.Sonatina.H.State} {o : FOut} {envNL0 : HEnv} {fr5_0 suspSpan : Frame} {rest : List Frame}
    (info : SolStringStorageInfo P b 0 payTy)
    (hslot : slot < 2 ^ 256) (hOW : oldWords < 2 ^ 256)
    (he : e ∈ G.heap) (hfit : baseOff + len ≤ e.len)
    (hwrE : ∀ j < len, Written G e.block (baseOff + j))
    (hbaseOff : baseOff + len < 2 ^ 256)
    (hlenEnc : 32 + ((len + 31) / 32) * 32 < 2 ^ 256)
    (hlen31Lt : len + 31 < 2 ^ 256) (hmul2Lt : len * 2 < 2 ^ 256) (hhdrLt : len * 2 + 1 < 2 ^ 256)
    (hroots0 : b.roots[0]? = some rt0) (hrt0Slot : isRootSlot rt0 = true)
    (hroots1 : b.roots[1]? = some rt1) (hrt1Slot : isRootSlot rt1 = true)
    (hroots2 : b.roots[2]? = some rt2) (hrt2Slot : isRootSlot rt2 = true)
    (hent : b.entries.find? (·.collection == payTy) = some entry0)
    (hspE : entry0.space = some .storage) (hcod : entry0.codec = none)
    (hpinE : P.types[entry0.entryTy]?.map (·.pinned) = some none)
    (hn0CR0 : n0 ≤ cR0) (hn0CR1 : n0 ≤ cR1) (hn0CR2 : n0 ≤ cR2)
    (hcR0Ne1 : cR0 ≠ cR1) (hcR2Ne1 : cR2 ≠ cR1) (hcSlNe0 : cSl ≠ cR0) (hcSlNe1 : cSl ≠ cR1)
    (hobjN0 : ∀ e' ∈ G.objs, e'.cell < n0)
    (hcapSpF : hasCapTargetDS P b vSpF = true) (hnf : NoFlags b)
    (hbNL : f.block? bidNewLong = some bNewLong) (hbNLP : bNewLong.phis = [])
    (hbNLB : bNewLong.body =
      [⟨[(vMul2L, .int 256)], .base (.bin .mul (.var vNewLen) (.imm 256 2))⟩,
       ⟨[(vHdrL, .int 256)], .base (.bin .add (.var vMul2L) (.imm 256 1))⟩,
       ⟨[], .base (.evm .sstore [.var vSlot, .var vHdrL])⟩,
       ⟨[(vNewWords, .int 256)], .base (.call wcU [.var vNewLen])⟩])
    (hbNLT : bNewLong.term = .base (.jump bidLongLoop))
    (hndNlU : [vSlot, vSliceObj, vOldWords, vNewLen, vMul2L, vHdrL, vNewWords].Nodup)
    (hbLL : f.block? bidLongLoop = some bLongLoop)
    (hbLLP : bLongLoop.phis = [⟨vIdxL, .int 256, [(.imm 256 0, bidNewLong), (.var vNextLPhi, bidLongBody)]⟩])
    (hbLLB : bLongLoop.body = [⟨[(vCL, .int 1)], .base (.cmp .lt (.var vIdxL) (.var vNewWords))⟩])
    (hbLLT : bLongLoop.term = .base (.br (.var vCL) bidLongBody bidLongExit))
    (hbidLlNe : bidNewLong ≠ bidLongBody)
    (hndLlU : [vSlot, vSliceObj, vOldWords, vNewWords, vIdxL, vCL].Nodup)
    (hbLB : f.block? bidLongBody = some bLongBody) (hbLBP : bLongBody.phis = [])
    (hbLBB : bLongBody.body =
      [⟨[(vOffL, .int 256)], .base (.bin .mul (.var vIdxL) (.imm 256 32))⟩,
       ⟨[(vPwL, .int 256)], .base (.call pwU [.var vSliceObj, .var vOffL])⟩,
       ⟨[(vLocL, locTypL)], .base (.call locU [.var vSlot, .var vSlot, .var vIdxL])⟩,
       ⟨[(vSlotIL, .int 256)], .extractConst (.var vLocL) 0⟩,
       ⟨[], .base (.evm .sstore [.var vSlotIL, .var vPwL])⟩,
       ⟨[(vNextLPhi, .int 256)], .base (.bin .add (.var vIdxL) (.imm 256 1))⟩])
    (hbLBT : bLongBody.term = .base (.jump bidLongLoop))
    (hndLbU : [vSlot, vSliceObj, vOldWords, vNewWords, vIdxL, vOffL, vPwL, vLocL, vSlotIL, vNextLPhi].Nodup)
    (hskipLong : skipEmptyJumps f 8 bidLongLoop bidLongExit = some (prevLongExit, bidTailJoin))
    (hbTJ : f.block? bidTailJoin = some bTailJoin)
    (hbTJP : bTailJoin.phis = [⟨vStartClear, .int 256, [(.imm 256 0, bidShortStore), (.var vNewWords, prevLongExit)]⟩] ∨
             bTailJoin.phis = [⟨vStartClear, .int 256, [(.var vNewWords, prevLongExit), (.imm 256 0, bidShortStore)]⟩])
    (hbTJB : bTailJoin.body = []) (hbTJT : bTailJoin.term = .base (.jump bidClearLoop))
    (hprevSLNe : bidShortStore ≠ prevLongExit) (hndTJ : [vSlot, vOldWords, vStartClear].Nodup)
    (hbCL : f.block? bidClearLoop = some bClearLoop)
    (hbCLP : bClearLoop.phis = [⟨vIdxC, .int 256, [(.var vStartClear, bidTailJoin), (.var vNextCPhi, bidClearBody)]⟩])
    (hbCLB : bClearLoop.body = [⟨[(vC, .int 1)], .base (.cmp .lt (.var vIdxC) (.var vOldWords))⟩])
    (hbCLT : bClearLoop.term = .base (.br (.var vC) bidClearBody bidClearDone))
    (hbidClNe : bidTailJoin ≠ bidClearBody)
    (hndClU : [vSlot, vOldWords, vStartClear, vIdxC, vC].Nodup)
    (hbCB : f.block? bidClearBody = some bClearBody) (hbCBP : bClearBody.phis = [])
    (hbCBB : bClearBody.body =
      [⟨[(vLocC, locTy)], .base (.call locU [.var vSlot, .var vSlot, .var vIdxC])⟩,
       ⟨[(vSlotIC, .int 256)], .extractConst (.var vLocC) 0⟩,
       ⟨[], .base (.evm .sstore [.var vSlotIC, .imm 256 0])⟩,
       ⟨[(vNextCPhi, .int 256)], .base (.bin .add (.var vIdxC) (.imm 256 1))⟩])
    (hbCBT : bClearBody.term = .base (.jump bidClearLoop))
    (hndCbU : [vSlot, vOldWords, vIdxC, vLocC, vSlotIC, vNextCPhi].Nodup)
    (hbCD : f.block? bidClearDone = some bClearDone)
    (hbCDP : bClearDone.phis = []) (hbCDB : bClearDone.body = []) (hbCDT : bClearDone.term = .base (.ret []))
    (hnb5 : b.blocks[5]? = some nb5) (hnb6 : b.blocks[6]? = some nb6)
    (hnb7 : b.blocks[7]? = some nb7) (hnb8 : b.blocks[8]? = some nb8) (hnb9 : b.blocks[9]? = some nb9)
    (hnb10 : b.blocks[10]? = some nb10) (hnb11 : b.blocks[11]? = some nb11) (hnb12 : b.blocks[12]? = some nb12)
    (hp6 : nb6.params = #[]) (hp7 : nb7.params = #[]) (hp8 : nb8.params = #[]) (hp9 : nb9.params = #[])
    (hp10 : nb10.params = #[]) (hp11 : nb11.params = #[]) (hp12 : nb12.params = #[])
    (htuNewLen : isU256Val P b vNewLenN = true)
    (hss5 : nb5.statements.toList =
      [⟨sid5_0, .define v2_5 (.const c2_5)⟩, ⟨sid5_1, .define vMul5 (.binary (.mul .wrapping) l5_1 r5_1)⟩,
       ⟨sid5_2, .define v1_5 (.const c1_5)⟩, ⟨sid5_3, .define vHdr5 (.binary (.add .wrapping) l5_2 r5_2)⟩,
       ⟨sid5_4, .store plS0_5 svHdr5⟩, ⟨sid5_5, .define vU0_5 (.const cu0_5)⟩,
       ⟨sid5_6, .define vNw5 (.call csW5 wcN aW5 eW5)⟩, ⟨sid5_7, .define vNwF5 (.forward fNw5)⟩,
       ⟨sid5_8, .store plR0_5 svNw5⟩, ⟨sid5_9, .define vU1_5 (.const cu1_5)⟩,
       ⟨sid5_10, .define v0_5 (.const c0_5)⟩, ⟨sid5_11, .define v0F_5 (.forward f0_5)⟩,
       ⟨sid5_12, .store plR1_5 sv0_5⟩])
    (htm5 : nb5.terminator = .goto t7_5)
    (hv25Lt : v2_5 < b.values.size) (hvMul5Lt : vMul5 < b.values.size) (hv15Lt : v1_5 < b.values.size)
    (hvHdr5Lt : vHdr5 < b.values.size) (hvU05Lt : vU0_5 < b.values.size) (hvNw5Lt : vNw5 < b.values.size)
    (hvNwF5Lt : vNwF5 < b.values.size) (hvU15Lt : vU1_5 < b.values.size) (hv05Lt : v0_5 < b.values.size) (hv0F5Lt : v0F_5 < b.values.size)
    (hnd5N : [0, vSp, vSpF, vOldW, vNewLenN, v2_5, vMul5, v1_5, vHdr5, vU0_5, vNw5, vNwF5, vU1_5, v0_5, v0F_5].Nodup)
    (htuMul5 : isU256Val P b vMul5 = true)
    (hc25 : sconstInt? P c2_5 = some 2) (hl51V : l5_1.value = vNewLenN) (hr51V : r5_1.value = v2_5)
    (hc15 : sconstInt? P c1_5 = some 1) (hl52V : l5_2.value = vMul5) (hr52V : r5_2.value = v1_5)
    (hplS05B : plS0_5.base = .capabilityTarget 0) (hplS05P : plS0_5.path.toList = [.field 0, .field 0])
    (hplS05Ty : isIntTy P plS0_5.ty 256 false = true) (hsvHdr5V : svHdr5.value = vHdr5)
    (hcu05 : sconstUnitIs cu0_5 = true) (haW5 : callArgsIs aW5 eW5 [vNewLenN] = true) (hfNw5V : fNw5.value = vNw5)
    (hplR05 : plR0_5.base = .root 0 ∧ plR0_5.path = #[]) (hsvNw5V : svNw5.value = vNwF5)
    (hcu15 : sconstUnitIs cu1_5 = true) (hc05 : sconstInt? P c0_5 = some 0) (hf05V : f0_5.value = v0_5)
    (hplR15 : plR1_5.base = .root 1 ∧ plR1_5.path = #[]) (hsv05V : sv0_5.value = v0F_5)
    (ht75B : t7_5.block = 7) (ht75A : t7_5.args = #[])
    (hss6 : nb6.statements.toList = [⟨sid6_0, .define vSc6 (.load plR0_6 md6)⟩, ⟨sid6_1, .define vScF6 (.forward fSc6)⟩, ⟨sid6_2, .store plR2_6 svSc6⟩])
    (htm6 : nb6.terminator = .goto t10_6)
    (hvSc6Lt : vSc6 < b.values.size) (hvScF6Lt : vScF6 < b.values.size) (hnd6N : [0, vOldW, vSc6, vScF6].Nodup)
    (hplR0_6 : plR0_6.base = .root 0 ∧ plR0_6.path = #[]) (hfSc6V : fSc6.value = vSc6)
    (hplR2_6 : plR2_6.base = .root 2 ∧ plR2_6.path = #[]) (hsvSc6V : svSc6.value = vScF6) (ht10_6B : t10_6.block = 10) (ht10_6A : t10_6.args = #[])
    (hss7 : nb7.statements.toList = [⟨sid7_0, .define vI7 (.load plR1_7 md7a)⟩, ⟨sid7_1, .define vIF7 (.forward fI7)⟩, ⟨sid7_2, .define vNw7 (.load plR0_7 md7b)⟩, ⟨sid7_3, .define vLt7 (.binary (.comp .lt) l7 r7)⟩])
    (htm7 : nb7.terminator = .branch cnd7 t8 t9)
    (hvI7Lt : vI7 < b.values.size) (hvIF7Lt : vIF7 < b.values.size) (hvNw7Lt : vNw7 < b.values.size) (hvLt7Lt : vLt7 < b.values.size)
    (hnd7N : [0, vSp, vSpF, vOldW, vI7, vIF7, vNw7, vLt7].Nodup) (htuIF7 : isU256Val P b vIF7 = true)
    (hplR1_7 : plR1_7.base = .root 1 ∧ plR1_7.path = #[]) (hfI7V : fI7.value = vI7)
    (hplR0_7 : plR0_7.base = .root 0 ∧ plR0_7.path = #[]) (hl7V : l7.value = vIF7) (hr7V : r7.value = vNw7)
    (hcnd7V : cnd7.value = vLt7) (ht8B : t8.block = 8) (ht8A : t8.args = #[]) (ht9B : t9.block = 9) (ht9A : t9.args = #[])
    (hss8 : nb8.statements.toList =
      [⟨sid8_0, .define vI0_8 (.load plR1a_8 md8a)⟩, ⟨sid8_1, .define vIF0_8 (.forward fI0_8)⟩,
       ⟨sid8_2, .define v32_8 (.const c32_8)⟩, ⟨sid8_3, .define vOff_8 (.binary (.mul .wrapping) l8_1 r8_1)⟩,
       ⟨sid8_4, .define vMS_8 (.makeView plSp_8 .read)⟩, ⟨sid8_5, .define vPw_8 (.call csPw_8 pwN aPw_8 ePw_8)⟩,
       ⟨sid8_6, .define vKey_8 (.load plR1b_8 md8b)⟩, ⟨sid8_7, .store plEnt_8 svPw_8⟩,
       ⟨sid8_8, .define vU0_8 (.const cu0_8)⟩, ⟨sid8_9, .define v1_8 (.const c1_8)⟩,
       ⟨sid8_10, .define vI1_8 (.load plR1c_8 md8c)⟩, ⟨sid8_11, .define vNxt_8 (.binary (.add .wrapping) l8_2 r8_2)⟩,
       ⟨sid8_12, .define vNxtF_8 (.forward fNxt_8)⟩, ⟨sid8_13, .store plR1d_8 svNxt_8⟩, ⟨sid8_14, .define vU1_8 (.const cu1_8)⟩])
    (htm8 : nb8.terminator = .goto t7_8)
    (hvI08Lt : vI0_8 < b.values.size) (hvIF08Lt : vIF0_8 < b.values.size) (hv328Lt : v32_8 < b.values.size)
    (hvOff8Lt : vOff_8 < b.values.size) (hvMS8Lt : vMS_8 < b.values.size) (hvPw8Lt : vPw_8 < b.values.size)
    (hvKey8Lt : vKey_8 < b.values.size) (hvU08Lt : vU0_8 < b.values.size) (hv18Lt : v1_8 < b.values.size)
    (hvI18Lt : vI1_8 < b.values.size) (hvNxt8Lt : vNxt_8 < b.values.size) (hvNxtF8Lt : vNxtF_8 < b.values.size) (hvU18Lt : vU1_8 < b.values.size)
    (hnd8N : [0, vSp, vSpF, vOldW, vI0_8, vIF0_8, v32_8, vOff_8, vMS_8, vPw_8, vKey_8, vU0_8, v1_8, vI1_8, vNxt_8, vNxtF_8, vU1_8].Nodup)
    (htuIF08 : isU256Val P b vIF0_8 = true) (htuI18 : isU256Val P b vI1_8 = true)
    (hplR1a_8 : plR1a_8.base = .root 1 ∧ plR1a_8.path = #[]) (hfI08V : fI0_8.value = vI0_8)
    (hc32_8 : sconstInt? P c32_8 = some 32) (hl81V : l8_1.value = vIF0_8) (hr81V : r8_1.value = v32_8)
    (hplSp_8 : plSp_8.base = .capabilityTarget vSpF ∧ plSp_8.path = #[]) (haPw8 : callArgsIs aPw_8 ePw_8 [vMS_8, vOff_8] = true)
    (hplR1b_8 : plR1b_8.base = .root 1 ∧ plR1b_8.path = #[])
    (hplEnt8B : plEnt_8.base = .capabilityTarget 0) (hplEnt8P : plEnt_8.path.toList = [.field 0, .entry vKey_8])
    (hplEnt8Ty : isIntTy P plEnt_8.ty 256 false = true) (hsvPw8V : svPw_8.value = vPw_8)
    (hcu0_8 : sconstUnitIs cu0_8 = true) (hc1_8 : sconstInt? P c1_8 = some 1)
    (hplR1c_8 : plR1c_8.base = .root 1 ∧ plR1c_8.path = #[])
    (hl82V : l8_2.value = vI1_8) (hr82V : r8_2.value = v1_8) (hfNxt8V : fNxt_8.value = vNxt_8)
    (hplR1d_8 : plR1d_8.base = .root 1 ∧ plR1d_8.path = #[]) (hsvNxt8V : svNxt_8.value = vNxtF_8)
    (hcu1_8 : sconstUnitIs cu1_8 = true) (ht78B : t7_8.block = 7) (ht78A : t7_8.args = #[])
    (hss9 : nb9.statements.toList = [⟨sid9_0, .end vSp⟩, ⟨sid9_1, .define vU0_9 (.const cu0_9)⟩, ⟨sid9_2, .define vU1_9 (.forward fu0_9)⟩])
    (htm9 : nb9.terminator = .goto t6_9)
    (hvU09Lt : vU0_9 < b.values.size) (hvU19Lt : vU1_9 < b.values.size) (hnd9N : [0, vOldW, vU0_9, vU1_9].Nodup)
    (hcu0_9 : sconstUnitIs cu0_9 = true) (hfu09V : fu0_9.value = vU0_9) (ht69B : t6_9.block = 6) (ht69A : t6_9.args = #[])
    (hss10 : nb10.statements.toList = [⟨sid10_0, .define vI10 (.load plR2_10 md10)⟩, ⟨sid10_1, .define vIF10 (.forward fI10)⟩, ⟨sid10_2, .define vLt10 (.binary (.comp .lt) l10 r10)⟩])
    (htm10 : nb10.terminator = .branch cnd10 t11 t12)
    (hvI10Lt : vI10 < b.values.size) (hvIF10Lt : vIF10 < b.values.size) (hvLt10Lt : vLt10 < b.values.size)
    (hnd10N : [0, vOldW, vI10, vIF10, vLt10].Nodup) (htuIF10 : isU256Val P b vIF10 = true)
    (hplR2_10 : plR2_10.base = .root 2 ∧ plR2_10.path = #[]) (hfI10V : fI10.value = vI10)
    (hl10V : l10.value = vIF10) (hr10V : r10.value = vOldW) (hcnd10V : cnd10.value = vLt10)
    (ht11B : t11.block = 11) (ht11A : t11.args = #[]) (ht12B : t12.block = 12) (ht12A : t12.args = #[])
    (hss11 : nb11.statements.toList =
      [⟨sid11_0, .define v0_11 (.const c0_11)⟩, ⟨sid11_1, .define vKey11 (.load plR2a_11 md11a)⟩,
       ⟨sid11_2, .store plEnt11 sv0_11⟩, ⟨sid11_3, .define vU0_11 (.const cu0_11)⟩,
       ⟨sid11_4, .define v1_11 (.const c1_11)⟩, ⟨sid11_5, .define vI1_11 (.load plR2b_11 md11b)⟩,
       ⟨sid11_6, .define vNxt11 (.binary (.add .wrapping) l11 r11)⟩, ⟨sid11_7, .define vNxtF11 (.forward fNxt11)⟩,
       ⟨sid11_8, .store plR2c_11 svNxt11⟩, ⟨sid11_9, .define vU1_11 (.const cu1_11)⟩])
    (htm11 : nb11.terminator = .goto t10_11)
    (hv011Lt : v0_11 < b.values.size) (hvKey11Lt : vKey11 < b.values.size) (hvU011Lt : vU0_11 < b.values.size)
    (hv111Lt : v1_11 < b.values.size) (hvI111Lt : vI1_11 < b.values.size) (hvNxt11Lt : vNxt11 < b.values.size)
    (hvNxtF11Lt : vNxtF11 < b.values.size) (hvU111Lt : vU1_11 < b.values.size)
    (hnd11N : [0, vOldW, v0_11, vKey11, vU0_11, v1_11, vI1_11, vNxt11, vNxtF11, vU1_11].Nodup)
    (htuI111 : isU256Val P b vI1_11 = true) (hc0_11 : sconstInt? P c0_11 = some 0)
    (hplR2a_11 : plR2a_11.base = .root 2 ∧ plR2a_11.path = #[])
    (hplEnt11B : plEnt11.base = .capabilityTarget 0) (hplEnt11P : plEnt11.path.toList = [.field 0, .entry vKey11])
    (hplEnt11Ty : isIntTy P plEnt11.ty 256 false = true) (hsv0_11V : sv0_11.value = v0_11)
    (hcu0_11 : sconstUnitIs cu0_11 = true) (hc1_11 : sconstInt? P c1_11 = some 1)
    (hplR2b_11 : plR2b_11.base = .root 2 ∧ plR2b_11.path = #[])
    (hl11V : l11.value = vI1_11) (hr11V : r11.value = v1_11) (hfNxt11V : fNxt11.value = vNxt11)
    (hplR2c_11 : plR2c_11.base = .root 2 ∧ plR2c_11.path = #[]) (hsvNxt11V : svNxt11.value = vNxtF11)
    (hcu1_11 : sconstUnitIs cu1_11 = true) (ht10_11B : t10_11.block = 10) (ht10_11A : t10_11.args = #[])
    (hss12 : nb12.statements.toList = [⟨sid12_0, .define vU0_12 (.const cu0_12)⟩])
    (htm12 : nb12.terminator = .return none)
    (hvU012Lt : vU0_12 < b.values.size) (hcu0_12 : sconstUnitIs cu0_12 = true)
    (hpwOk : payloadWordOk P S.module pwU pwN = true)
    (hwcOk : wordCountOk P S.module wcU wcN = true)
    (hlocOk : payloadLocateOk P S.module locU entry0.locate = true)
    (hslide : ∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
      cEnd.pending = some ⟨.slide, #[]⟩ → NoFlags cEnd.body →
      (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
      Steps P (specHost regionLen creations) I ⟨suspSpan :: cEnd :: restE⟩ sE wE
        ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE)
    (hrelS3 : StRel G s3 w st2) (hckS3 : CellsKeep n0 s0 s3 G G)
    (hobj2 : ObjBlock st2 objBlk 64)
    (hwrObj0 : (st2.cellsAt objBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hwrObj1 : (st2.cellsAt objBlk 32 32).all Fe.Sonatina.H.MByte.written = true)
    (hldObj0 : st2.load objBlk 0 (.int 256) = some (.ptr e.block baseOff))
    (hldObj1 : st2.load objBlk 32 (.int 256) = some (.int 256 len))
    (hcR0Lt3 : cR0 < s3.cells.size) (hcR1Lt3 : cR1 < s3.cells.size) (hcR2Lt3 : cR2 < s3.cells.size)
    (hcSlLt3 : cSl < s3.cells.size)
    (hcSl3 : s3.cells[cSl]? = some (some (.agg #[.ptr (e.addr + baseOff), .int len])))
    (hNL0_slot : envNL0[vSlot]? = some (.int 256 slot))
    (hNL0_obj : envNL0[vSliceObj]? = some (.ptr objBlk 0))
    (hNL0_ow : envNL0[vOldWords]? = some (.int 256 oldWords))
    (hNL0_nl : envNL0[vNewLen]? = some (.int 256 len))
    (hblksNL : ExecBlocks S I f envNL0 (some bidOldJoin) bidNewLong st2 o)
    (h50F : fr5_0.func = gN) (h50B : fr5_0.body = b) (h50Blk : fr5_0.block = 5) (h50St : fr5_0.stmt = 0)
    (h50W : fr5_0.work = []) (h50Pend : fr5_0.pending = none) (h50Sz : fr5_0.env.size = b.values.size)
    (h50SessEq : fr5_0.sessions = #[(vSp, suspSpan, #[])]) (h50BorEq : fr5_0.borrows = #[])
    (h50_r0 : fr5_0.roots[0]? = some (some (.cell cR0 [])))
    (h50_r1 : fr5_0.roots[1]? = some (some (.cell cR1 [])))
    (h50_r2 : fr5_0.roots[2]? = some (some (.cell cR2 [])))
    (h50_0 : fr5_0.env[0]? = some (some (.ref (.host .storage slot none))))
    (h50_spF : fr5_0.env[vSpF]? = some (some (.ref (.cell cSl []))))
    (h50_ow : fr5_0.env[vOldW]? = some (some (.int oldWords)))
    (h50_nl : fr5_0.env[vNewLenN]? = some (some (.int len))) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ s' w' frRet,
        CellsKeep n0 s0 s' G G ∧
        Steps P (specHost regionLen creations) I ⟨fr5_0 :: rest⟩ s3 w ⟨frRet :: rest⟩ s' w' ∧
        AtReturn frRet unitValue ∧ vals = [] ∧ StRel G s' w' hs') ∧
    (∀ out, o = .halt out →
      ∃ m s' w' e',
        Steps P (specHost regionLen creations) I ⟨fr5_0 :: rest⟩ s3 w m s' w' ∧
        StepExits P (specHost regionLen creations) I m s' w' e' ∧
        OutMatches out e') := by
  have hmul2W := wrap_mul_lt_ds hmul2Lt
  have hadd1W := wrap_add_lt_ds hhdrLt
  obtain ⟨boNL, hbmNL, hresNL⟩ := hblocks_step_body hbNL hbNLP hblksNL
  rw [hbNLB] at hbmNL
  -- U: bNewLong[0..1]: len*2, len*2 + 1
  obtain ⟨envNL1, hbvNL1, hbmNL1⟩ := hbody_step_ok_ds (vals := [.int 256 (len * 2)]) (st1 := st2) hbmNL (by
    show stepInst S.ctx I envNL0 st2 _ = _
    simp only [stepInst, evalOp, hNL0_nl, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
      Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hmul2W, ↓reduceIte]; rfl)
  have henvNL1 := bindVals_one_eq hbvNL1; subst henvNL1
  obtain ⟨envNL2, hbvNL2, hbmNL2⟩ := hbody_step_ok_ds (vals := [.int 256 (len * 2 + 1)]) (st1 := st2) hbmNL1 (by
    simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
      Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hadd1W, ↓reduceIte]; rfl)
  have henvNL2 := bindVals_one_eq hbvNL2; subst henvNL2
  have hSt5 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid5_0, .define v2_5 (.const c2_5)⟩, ⟨sid5_1, .define vMul5 (.binary (.mul .wrapping) l5_1 r5_1)⟩,
        ⟨sid5_2, .define v1_5 (.const c1_5)⟩, ⟨sid5_3, .define vHdr5 (.binary (.add .wrapping) l5_2 r5_2)⟩,
        ⟨sid5_4, .store plS0_5 svHdr5⟩, ⟨sid5_5, .define vU0_5 (.const cu0_5)⟩,
        ⟨sid5_6, .define vNw5 (.call csW5 wcN aW5 eW5)⟩, ⟨sid5_7, .define vNwF5 (.forward fNw5)⟩,
        ⟨sid5_8, .store plR0_5 svNw5⟩, ⟨sid5_9, .define vU1_5 (.const cu1_5)⟩,
        ⟨sid5_10, .define v0_5 (.const c0_5)⟩, ⟨sid5_11, .define v0F_5 (.forward f0_5)⟩,
        ⟨sid5_12, .store plR1_5 sv0_5⟩][k]? = some st_k) →
      nb5.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss5]; exact hk
  have hSt5End : nb5.statements[13]? = none := by rw [← Array.getElem?_toList, hss5]; rfl
  have hplR05Eq : plR0_5 = ⟨.root 0, #[], plR0_5.ty⟩ := by cases plR0_5; simp at hplR05; simp [hplR05.1, hplR05.2]
  have hplR15Eq : plR1_5 = ⟨.root 1, #[], plR1_5.ty⟩ := by cases plR1_5; simp at hplR15; simp [hplR15.1, hplR15.2]
  have hN5_0 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr5_0) (rest := rest) (s := s3) (w := w)
    ⟨h50B ▸ hnf, by rw [h50B, h50Blk]; exact hnb5, by rw [h50St]; exact hSt5 0 _ rfl, h50W⟩
    hc25 (by decide) (by rw [h50Sz]; exact hv25Lt)
  let fr5_1 := (fr5_0.setVal v2_5 (.int 2)).succ
  have hN5_1 := step_define_u256_mulWrap_le_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr5_1) (rest := rest) (s := s3) (w := w)
    ⟨h50B ▸ hnf, by show fr5_0.body.blocks[fr5_0.block]? = _; rw [h50B, h50Blk]; exact hnb5,
     by show nb5.statements[fr5_0.stmt + 1]? = _; rw [h50St]; exact hSt5 1 _ rfl, rfl⟩
    (by rw [hl51V, succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 4) (j := 5) rfl rfl (by decide))]; exact h50_nl)
    (by rw [hr51V]; exact succ_setVal_env_self (fr := fr5_0) (by rw [h50Sz]; exact hv25Lt))
    (by show isU256Val P fr5_0.body l5_1.value = true; rw [h50B, hl51V]; exact htuNewLen)
    hmul2Lt (by rw [succ_setVal_env_size, h50Sz]; exact hvMul5Lt)
  let fr5_2 := (fr5_1.setVal vMul5 (.int ((len * 2 : Nat) : Int))).succ
  have hN5_2 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr5_2) (rest := rest) (s := s3) (w := w)
    ⟨h50B ▸ hnf, by show fr5_0.body.blocks[fr5_0.block]? = _; rw [h50B, h50Blk]; exact hnb5,
     by show nb5.statements[fr5_0.stmt + 1 + 1]? = _; rw [h50St]; exact hSt5 2 _ rfl, rfl⟩
    hc15 (by decide) (by rw [succ_setVal_env_size, succ_setVal_env_size, h50Sz]; exact hv15Lt)
  let fr5_3 := (fr5_2.setVal v1_5 (.int 1)).succ
  have hN5_3 := step_define_u256_addWrap_le_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr5_3) (rest := rest) (s := s3) (w := w)
    ⟨h50B ▸ hnf, by show fr5_0.body.blocks[fr5_0.block]? = _; rw [h50B, h50Blk]; exact hnb5,
     by show nb5.statements[fr5_0.stmt + 1 + 1 + 1]? = _; rw [h50St]; exact hSt5 3 _ rfl, rfl⟩
    (by rw [hl52V, succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 6) (j := 7) rfl rfl (by decide))]
        exact succ_setVal_env_self (fr := fr5_1) (by rw [succ_setVal_env_size, h50Sz]; exact hvMul5Lt))
    (by rw [hr52V]; exact succ_setVal_env_self (fr := fr5_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h50Sz]; exact hv15Lt))
    (by show isU256Val P fr5_0.body l5_2.value = true; rw [h50B, hl52V]; exact htuMul5)
    hhdrLt (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h50Sz]; exact hvHdr5Lt)
  let fr5_4 := (fr5_3.setVal vHdr5 (.int ((len * 2 + 1 : Nat) : Int))).succ
  have hPre54 : Steps P (specHost regionLen creations) I ⟨fr5_0 :: rest⟩ s3 w ⟨fr5_4 :: rest⟩ s3 w :=
    .step hN5_0 (.step hN5_1 (.step hN5_2 (.single hN5_3)))
  -- SSTORE on head slot: case split on I.perm!
  have hSstoreU := stepInst_sstore_ops (c := S.ctx) (I := I) (st := st2)
    (env := (envNL0.insert vMul2L (.int 256 (len * 2))).insert vHdrL (.int 256 (len * 2 + 1)))
    (o0 := .var vSlot) (o1 := .var vHdrL) (a := slot) (y := len * 2 + 1)
    (by simp only [evalOp,
          env_get_ne (nodup_ne_ds hndNlU (i := 5) (j := 0) rfl rfl (by decide)),
          env_get_ne (nodup_ne_ds hndNlU (i := 4) (j := 0) rfl rfl (by decide))]; exact hNL0_slot)
    (by simp only [evalOp, Std.TreeMap.getElem?_insert_self])
  have hN5_4 := steps_store_solStringHead (regionLen := regionLen) (creations := creations) (I := I) (h50B ▸ info)
    (fr := fr5_4) (blk := nb5) (rest := rest) (s := s3) (w := w) (slot := slot) (val := len * 2 + 1)
    ⟨h50B ▸ hnf, by show fr5_0.body.blocks[fr5_0.block]? = _; rw [h50B, h50Blk]; exact hnb5,
     by show nb5.statements[fr5_0.stmt + 1 + 1 + 1 + 1]? = _; rw [h50St]; exact hSt5 4 _ rfl, rfl⟩
    hplS05B hplS05P hplS05Ty
    (by rw [succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 8) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 7) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 5) rfl rfl (by decide))]; exact h50_0)
    (by rw [hsvHdr5V]; exact succ_setVal_env_self (fr := fr5_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h50Sz]; exact hvHdr5Lt))
    hhdrLt
  cases hperm : I.perm with
  | false =>
    rw [hperm] at hSstoreU; simp only [Bool.false_eq_true, ↓reduceIte] at hSstoreU
    have hboStat : boNL = .halt (.ends (.error .static)) := by
      cases hbmNL2 with
      | step hi _ _ => rw [hSstoreU] at hi; cases hi
      | exit hi => rw [hSstoreU] at hi; cases hi; rfl
      | ub hi => rw [hSstoreU] at hi; cases hi
      | alloca hsi _ _ _ _ _ => cases hsi
      | objAlloc hsi _ _ _ _ _ => cases hsi
      | malloc hsi _ _ _ _ _ _ _ => cases hsi
      | exhausted hsi _ _ _ => cases hsi
      | call hsi _ _ _ _ => cases hsi
      | callHalt hsi _ _ => cases hsi
    rw [hboStat] at hresNL
    refine ⟨fun _ _ h => (by rw [hresNL] at h; cases h), fun out' h => ?_⟩
    rw [hresNL] at h; cases h
    obtain ⟨m, hstM, hExM⟩ := hN5_4.2 hperm
    exact ⟨m, s3, w, .static, hPre54.trans hstM, hExM, .static, rfl, .static⟩
  | true =>
    rw [hperm] at hSstoreU; simp only [↓reduceIte] at hSstoreU
    let st3 : Fe.Sonatina.H.State :=
      { st2 with world := { st2.world with accounts := storeWord I.codeOwner st2.world.accounts (UInt256.ofNat slot) (UInt256.ofNat (len * 2 + 1)) } }
    obtain ⟨envNL3, hbvNL3, hbmNL3⟩ := hbody_step_ok_ds (vals := []) (st1 := st3) hbmNL2 hSstoreU
    have henvNL3 : envNL3 = (envNL0.insert vMul2L (.int 256 (len * 2))).insert vHdrL (.int 256 (len * 2 + 1)) := by
      simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil,
        Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at hbvNL3
      exact hbvNL3.symm
    subst henvNL3
    -- U: bNewLong[3]: vNewWords = word_count(len)
    let newWords := wordCount len
    have hNW32 : newWords * 32 < 2 ^ 256 := by dsimp [newWords]; unfold wordCount; omega
    obtain ⟨oWc, hcWc, hbmNL4⟩ := hbody_call_out_ds (vs := [.int 256 len]) hbmNL3 (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp,
        env_get_ne (nodup_ne_ds hndNlU (i := 5) (j := 3) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndNlU (i := 4) (j := 3) rfl rfl (by decide)), hNL0_nl, pure_bind]; rfl)
    have ⟨hoWc, _, _⟩ := wordCount_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s3) (w := stored I w slot (len * 2 + 1)) (rest := []) hwcOk hlen31Lt hcWc
    subst hoWc
    obtain ⟨envNL4, hbvNL4, hbmNL5⟩ := hbmNL4
    have henvNL4 := bindVals_one_eq hbvNL4; subst henvNL4
    have hboNL := hbody_nil_eq hbmNL5; subst hboNL; dsimp only at hresNL
    have hblksLL := hblocks_jump_next_ds hbNLT hresNL
    -- N: nb5[5..12] -> goto 7
    let w1 : World := stored I w slot (len * 2 + 1)
    have hrelW1 : StRel G s3 w1 st3 := stRel_sstore_ds hrelS3
    let fr5_5_raw := fr5_4.succ
    obtain ⟨fr5_5, hfr5_5Eq, h55F, h55B, h55Blk, h55St, h55W, h55Pend, h55Rts, h55Sz, h55Env, h55Sess, h55Bor, _⟩ :=
      frame_seal_ds (fr := fr5_5_raw) (f := gN) (b := b) (blk := 5) (st := 5) (rs := fr5_5_raw.roots) (n := b.values.size)
        h50F h50B h50Blk (by show fr5_0.stmt + 1 + 1 + 1 + 1 + 1 = 5; rw [h50St])
        rfl h50Pend rfl (by simp only [fr5_5_raw, fr5_4, fr5_3, fr5_2, fr5_1, succ_setVal_env_size, show fr5_5_raw.env.size = fr5_4.env.size from rfl, h50Sz])
    have h55_r0 : fr5_5.roots[0]? = some (some (.cell cR0 [])) := by
      rw [h55Rts]; change fr5_4.roots[0]? = _
      exact succ_setVal_rootK_ds (h50B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h50B ▸ hroots0) hrt0Slot
        (succ_setVal_rootK_ds (h50B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h50B ▸ hroots0) hrt0Slot h50_r0)))
    have h55_r1 : fr5_5.roots[1]? = some (some (.cell cR1 [])) := by
      rw [h55Rts]; change fr5_4.roots[1]? = _
      exact succ_setVal_rootK_ds (h50B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h50B ▸ hroots1) hrt1Slot
        (succ_setVal_rootK_ds (h50B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h50B ▸ hroots1) hrt1Slot h50_r1)))
    have h55_r2 : fr5_5.roots[2]? = some (some (.cell cR2 [])) := by
      rw [h55Rts]; change fr5_4.roots[2]? = _
      exact succ_setVal_rootK_ds (h50B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h50B ▸ hroots2) hrt2Slot
        (succ_setVal_rootK_ds (h50B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h50B ▸ hroots2) hrt2Slot h50_r2)))
    have h55_0 : fr5_5.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h55Env]; change fr5_4.env[0]? = _
      rw [succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 8) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 7) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 5) rfl rfl (by decide))]; exact h50_0
    have h55_spF : fr5_5.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
      rw [h55Env]; change fr5_4.env[vSpF]? = _
      rw [succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 2) (j := 8) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 2) (j := 7) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 2) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 2) (j := 5) rfl rfl (by decide))]; exact h50_spF
    have h55_ow : fr5_5.env[vOldW]? = some (some (.int oldWords)) := by
      rw [h55Env]; change fr5_4.env[vOldW]? = _
      rw [succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 3) (j := 8) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 3) (j := 7) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 3) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 3) (j := 5) rfl rfl (by decide))]; exact h50_ow
    have h55_nl : fr5_5.env[vNewLenN]? = some (some (.int len)) := by
      rw [h55Env]; change fr5_4.env[vNewLenN]? = _
      rw [succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 4) (j := 8) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 4) (j := 7) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 4) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 4) (j := 5) rfl rfl (by decide))]; exact h50_nl
    have hN5_5 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr5_5) (rest := rest) (s := s3) (w := w1)
      ⟨h55B ▸ hnf, by rw [h55B, h55Blk]; exact hnb5, by rw [h55St]; exact hSt5 5 _ rfl, h55W⟩
      hcu05 (by rw [h55Sz]; exact hvU05Lt)
    let fr5_6 := (fr5_5.setVal vU0_5 unitValue).succ
    obtain ⟨heW5, hmaW5⟩ := mapM_args_1_ds (fr := fr5_6) haW5
      (by rw [succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 4) (j := 9) rfl rfl (by decide))]; exact h55_nl)
    subst heW5
    have hwcBody : (bodyOf P wcN).isSome = true := by
      cases h : bodyOf P wcN with | none => unfold wordCountOk at hwcOk; simp [h] at hwcOk | some _ => rfl
    have hWcRet := (wordCount_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s3) (w := w1) (rest := { fr5_6 with work := [], pending := some ⟨.define vNw5, #[]⟩ } :: rest)
      hwcOk hlen31Lt hcWc).2.2
    have hN5_6 : Steps P (specHost regionLen creations) I ⟨fr5_6 :: rest⟩ s3 w1
        ⟨(fr5_6.setVal vNw5 (.int newWords)).succ :: rest⟩ s3 w1 :=
      steps_call_body_define
        ⟨h55B ▸ hnf, by show fr5_5.body.blocks[fr5_5.block]? = _; rw [h55B, h55Blk]; exact hnb5,
         by show nb5.statements[fr5_5.stmt + 1]? = _; rw [h55St]; exact hSt5 6 _ rfl, rfl⟩
        hmaW5 hwcBody (by rw [succ_setVal_env_size, h55Sz]; exact hvNw5Lt) h55Pend hWcRet
    let fr5_7 := (fr5_6.setVal vNw5 (.int newWords)).succ
    have hN5_7 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr5_7) (rest := rest) (s := s3) (w := w1)
      ⟨h55B ▸ hnf, by show fr5_5.body.blocks[fr5_5.block]? = _; rw [h55B, h55Blk]; exact hnb5,
       by show nb5.statements[fr5_5.stmt + 1 + 1]? = _; rw [h55St]; exact hSt5 7 _ rfl, rfl⟩
      (by rw [hfNw5V]; exact succ_setVal_env_self (fr := fr5_6) (by rw [succ_setVal_env_size, h55Sz]; exact hvNw5Lt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, h55Sz]; exact hvNwF5Lt)
    let fr5_8 := (fr5_7.setVal vNwF5 (.int newWords)).succ
    let s4 : InterpState := { s3 with cells := s3.cells.set! cR0 (some (.int newWords)) }
    have hN5_8 : Steps P (specHost regionLen creations) I ⟨fr5_8 :: rest⟩ s3 w1 ⟨fr5_8.succ :: rest⟩ s4 w1 :=
      steps_store_rootK_ds
        ⟨h55B ▸ hnf, by show fr5_5.body.blocks[fr5_5.block]? = _; rw [h55B, h55Blk]; exact hnb5,
         by show nb5.statements[fr5_5.stmt + 1 + 1 + 1]? = _; rw [h55St, ← hplR05Eq]; exact hSt5 8 _ rfl, rfl⟩
        (h55B ▸ hroots0) (succ_setVal_rootK_ds (h55B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h55B ▸ hroots0) hrt0Slot
          (succ_setVal_rootK_ds (h55B ▸ hroots0) hrt0Slot h55_r0)))
        (by rw [hsvNw5V]; exact succ_setVal_env_self (fr := fr5_7) (by rw [succ_setVal_env_size, succ_setVal_env_size, h55Sz]; exact hvNwF5Lt))
        hcR0Lt3
    let fr5_9 := fr5_8.succ
    have hN5_9 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr5_9) (rest := rest) (s := s4) (w := w1)
      ⟨h55B ▸ hnf, by show fr5_5.body.blocks[fr5_5.block]? = _; rw [h55B, h55Blk]; exact hnb5,
       by show nb5.statements[fr5_5.stmt + 1 + 1 + 1 + 1]? = _; rw [h55St]; exact hSt5 9 _ rfl, rfl⟩
      hcu15 (by rw [show fr5_9.env.size = fr5_8.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h55Sz]; exact hvU15Lt)
    let fr5_10_raw := (fr5_9.setVal vU1_5 unitValue).succ
    obtain ⟨fr5_10, hfr5_10Eq, _, h510B, h510Blk, h510St, h510W, h510Pend, h510Rts, h510Sz, h510Env, h510Sess, h510Bor, _⟩ :=
      frame_seal_ds (fr := fr5_10_raw) (f := gN) (b := b) (blk := 5) (st := 10) (rs := fr5_10_raw.roots) (n := b.values.size)
        h55F h55B h55Blk (by show fr5_5.stmt + 1 + 1 + 1 + 1 + 1 = 10; rw [h55St])
        rfl h55Pend rfl (by simp only [fr5_10_raw, fr5_9, fr5_8, fr5_7, fr5_6, succ_setVal_env_size, show fr5_9.env.size = fr5_8.env.size from rfl, h55Sz])
    have h510_r0 : fr5_10.roots[0]? = some (some (.cell cR0 [])) := by
      rw [h510Rts]
      have h1 : fr5_8.roots[0]? = some (some (.cell cR0 [])) :=
        succ_setVal_rootK_ds (h55B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h55B ▸ hroots0) hrt0Slot
          (succ_setVal_rootK_ds (h55B ▸ hroots0) hrt0Slot h55_r0))
      have h2 : fr5_9.roots[0]? = some (some (.cell cR0 [])) := h1
      exact succ_setVal_rootK_ds (h55B ▸ hroots0) hrt0Slot h2
    have h510_r1 : fr5_10.roots[1]? = some (some (.cell cR1 [])) := by
      rw [h510Rts]
      have h1 : fr5_8.roots[1]? = some (some (.cell cR1 [])) :=
        succ_setVal_rootK_ds (h55B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h55B ▸ hroots1) hrt1Slot
          (succ_setVal_rootK_ds (h55B ▸ hroots1) hrt1Slot h55_r1))
      have h2 : fr5_9.roots[1]? = some (some (.cell cR1 [])) := h1
      exact succ_setVal_rootK_ds (h55B ▸ hroots1) hrt1Slot h2
    have h510_r2 : fr5_10.roots[2]? = some (some (.cell cR2 [])) := by
      rw [h510Rts]
      have h1 : fr5_8.roots[2]? = some (some (.cell cR2 [])) :=
        succ_setVal_rootK_ds (h55B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h55B ▸ hroots2) hrt2Slot
          (succ_setVal_rootK_ds (h55B ▸ hroots2) hrt2Slot h55_r2))
      have h2 : fr5_9.roots[2]? = some (some (.cell cR2 [])) := h1
      exact succ_setVal_rootK_ds (h55B ▸ hroots2) hrt2Slot h2
    have h510_0 : fr5_10.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h510Env, succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 12) rfl rfl (by decide)),
        show fr5_9.env = fr5_8.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 11) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 9) rfl rfl (by decide))]; exact h55_0
    have h510_spF : fr5_10.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
      rw [h510Env, succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 2) (j := 12) rfl rfl (by decide)),
        show fr5_9.env = fr5_8.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 2) (j := 11) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 2) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 2) (j := 9) rfl rfl (by decide))]; exact h55_spF
    have h510_ow : fr5_10.env[vOldW]? = some (some (.int oldWords)) := by
      rw [h510Env, succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 3) (j := 12) rfl rfl (by decide)),
        show fr5_9.env = fr5_8.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 3) (j := 11) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 3) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 3) (j := 9) rfl rfl (by decide))]; exact h55_ow
    have hN5_10 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr5_10) (rest := rest) (s := s4) (w := w1)
      ⟨h510B ▸ hnf, by rw [h510B, h510Blk]; exact hnb5, by rw [h510St]; exact hSt5 10 _ rfl, h510W⟩
      hc05 (by decide) (by rw [h510Sz]; exact hv05Lt)
    let fr5_11 := (fr5_10.setVal v0_5 (.int 0)).succ
    have hN5_11 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr5_11) (rest := rest) (s := s4) (w := w1)
      ⟨h510B ▸ hnf, by show fr5_10.body.blocks[fr5_10.block]? = _; rw [h510B, h510Blk]; exact hnb5,
       by show nb5.statements[fr5_10.stmt + 1]? = _; rw [h510St]; exact hSt5 11 _ rfl, rfl⟩
      (by rw [hf05V]; exact succ_setVal_env_self (fr := fr5_10) (by rw [h510Sz]; exact hv05Lt))
      (by rw [succ_setVal_env_size, h510Sz]; exact hv0F5Lt)
    let fr5_12 := (fr5_11.setVal v0F_5 (.int 0)).succ
    have hcR1Lt4 : cR1 < s4.cells.size := by simpa [s4, Array.size_set!] using hcR1Lt3
    let s5 : InterpState := { s4 with cells := s4.cells.set! cR1 (some (.int 0)) }
    have hN5_12 : Steps P (specHost regionLen creations) I ⟨fr5_12 :: rest⟩ s4 w1 ⟨fr5_12.succ :: rest⟩ s5 w1 :=
      steps_store_rootK_ds
        ⟨h510B ▸ hnf, by show fr5_10.body.blocks[fr5_10.block]? = _; rw [h510B, h510Blk]; exact hnb5,
         by show nb5.statements[fr5_10.stmt + 1 + 1]? = _; rw [h510St, ← hplR15Eq]; exact hSt5 12 _ rfl, rfl⟩
        (h510B ▸ hroots1) (succ_setVal_rootK_ds (h510B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h510B ▸ hroots1) hrt1Slot h510_r1))
        (by rw [hsv05V]; exact succ_setVal_env_self (fr := fr5_11) (by rw [succ_setVal_env_size, h510Sz]; exact hv0F5Lt))
        hcR1Lt4
    let fr5_13 := fr5_12.succ
    have hG7 : StepTo P (specHost regionLen creations) I ⟨fr5_13 :: rest⟩ s5 w1
        ⟨{ fr5_13 with block := 7, stmt := 0, work := [] } :: rest⟩ s5 w1 := by
      have h := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr5_13) (blk := nb5) (tgtBlk := nb7) (tgt := t7_5)
        (rest := rest) (s := s5) (w := w1)
        (h510B ▸ hnf) (by show fr5_10.body.blocks[fr5_10.block]? = _; rw [h510B, h510Blk]; exact hnb5)
        (by show nb5.statements[fr5_10.stmt + 1 + 1 + 1]? = none; rw [h510St]; exact hSt5End) rfl htm5
        (by show fr5_10.body.blocks[t7_5.block]? = some nb7; rw [h510B, ht75B]; exact hnb7) hp7 ht75A
      simpa [ht75B] using h
    let fr7 : Frame := { fr5_13 with block := 7, stmt := 0, work := [] }
    have hrelS5 : StRel G s5 w1 st3 := stRel_setCell_fresh_ds (stRel_setCell_fresh_ds hrelW1 hn0CR0 hobjN0) hn0CR1 hobjN0
    have hckS5 : CellsKeep n0 s0 s5 G G :=
      cellsKeep_setCell_fresh_ds (cellsKeep_setCell_fresh_ds hckS3 hn0CR0 hcR0Lt3 hobjN0) hn0CR1 hcR1Lt4 hobjN0
    have hcR0Lt5 : cR0 < s5.cells.size := by simpa [s5, s4, Array.size_set!] using hcR0Lt3
    have hcR1Lt5 : cR1 < s5.cells.size := by simpa [s5, s4, Array.size_set!] using hcR1Lt3
    have hcR2Lt5 : cR2 < s5.cells.size := by simpa [s5, s4, Array.size_set!] using hcR2Lt3
    have hcSlLt5 : cSl < s5.cells.size := by simpa [s5, s4, Array.size_set!] using hcSlLt3
    have hcR0_5 : s5.cells[cR0]? = some (some (.int newWords)) := by
      simp [s5, s4, Array.set!, hcR0Ne1.symm, Array.set!, hcR0Lt3]
    have hcR1_5 : s5.cells[cR1]? = some (some (.int 0)) := by simp [s5, Array.set!, hcR1Lt4]
    have hcSl5 : s5.cells[cSl]? = some (some (.agg #[.ptr (e.addr + baseOff), .int len])) := by
      simp [s5, s4, Array.set!, hcSlNe1.symm, Array.set!, hcSlNe0.symm, hcSl3]
    have h7_r0 : fr7.roots[0]? = some (some (.cell cR0 [])) := by
      show fr5_12.roots[0]? = _
      exact succ_setVal_rootK_ds (h510B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h510B ▸ hroots0) hrt0Slot h510_r0)
    have h7_r1 : fr7.roots[1]? = some (some (.cell cR1 [])) := by
      show fr5_12.roots[1]? = _
      exact succ_setVal_rootK_ds (h510B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h510B ▸ hroots1) hrt1Slot h510_r1)
    have h7_r2 : fr7.roots[2]? = some (some (.cell cR2 [])) := by
      show fr5_12.roots[2]? = _
      exact succ_setVal_rootK_ds (h510B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h510B ▸ hroots2) hrt2Slot h510_r2)
    have h7_0 : fr7.env[0]? = some (some (.ref (.host .storage slot none))) := by
      show fr5_12.env[0]? = _
      rw [succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 14) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 0) (j := 13) rfl rfl (by decide))]; exact h510_0
    have h7_spF : fr7.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
      show fr5_12.env[vSpF]? = _
      rw [succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 2) (j := 14) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 2) (j := 13) rfl rfl (by decide))]; exact h510_spF
    have h7_ow : fr7.env[vOldW]? = some (some (.int oldWords)) := by
      show fr5_12.env[vOldW]? = _
      rw [succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 3) (j := 14) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd5N (i := 3) (j := 13) rfl rfl (by decide))]; exact h510_ow
    have hTo7 : Steps P (specHost regionLen creations) I ⟨fr5_0 :: rest⟩ s3 w ⟨fr7 :: rest⟩ s5 w1 := by
      have hA : Steps P (specHost regionLen creations) I ⟨fr5_0 :: rest⟩ s3 w ⟨fr5_5 :: rest⟩ s3 w1 := by
        rw [← hfr5_5Eq]; exact hPre54.trans (hN5_4.1 hperm)
      have hB : Steps P (specHost regionLen creations) I ⟨fr5_5 :: rest⟩ s3 w1 ⟨fr5_10 :: rest⟩ s4 w1 := by
        rw [← hfr5_10Eq]; exact .step hN5_5 (hN5_6.trans (.step hN5_7 (hN5_8.trans (.single hN5_9))))
      exact hA.trans (hB.trans (.step hN5_10 (.step hN5_11 (hN5_12.trans (.single hG7)))))
    let envLL : HEnv := ((envNL0.insert vMul2L (.int 256 (len * 2))).insert vHdrL (.int 256 (len * 2 + 1))).insert vNewWords (.int 256 newWords)
    obtain ⟨sL, wL, stL, envL, fr6, hrelL, hckL, hcR0LtL, hcR0L, hcR2LtL,
      hEvSlotL, hEvOWL, hEvNWL, hblksTJ, hStepsLoop,
      h6B, h6Blk, h6St, h6W, h6Pend, h6Sz, h6Sess, h6Bor, h6R0, h6R2, h6_0, h6_ow⟩ :=
      dynStringStore_longLoop (rest := rest) (s0 := s0) (n0 := n0)
        info hperm hslot he hfit hwrE hbaseOff hNW32
        hroots0 hrt0Slot hroots1 hrt1Slot hroots2 hrt2Slot hent hspE hcod hpinE
        hn0CR1 hcR0Ne1 hcR2Ne1 hcSlNe1 hobjN0 hcapSpF hnf
        hbLL hbLLP hbLLB hbLLT hbidLlNe hndLlU hbLB hbLBP hbLBB hbLBT hndLbU hskipLong
        hnb6 hnb7 hnb8 hnb9 hp6 hp7 hp8 hp9
        hss7 htm7 hvI7Lt hvIF7Lt hvNw7Lt hvLt7Lt hnd7N htuIF7 hplR1_7 hfI7V hplR0_7 hl7V hr7V hcnd7V ht8B ht8A ht9B ht9A
        hss8 htm8 hvI08Lt hvIF08Lt hv328Lt hvOff8Lt hvMS8Lt hvPw8Lt hvKey8Lt hvU08Lt hv18Lt hvI18Lt hvNxt8Lt hvNxtF8Lt hvU18Lt
        hnd8N htuIF08 htuI18 hplR1a_8 hfI08V hc32_8 hl81V hr81V hplSp_8 haPw8 hplR1b_8 hplEnt8B hplEnt8P hplEnt8Ty
        hsvPw8V hcu0_8 hc1_8 hplR1c_8 hl82V hr82V hfNxt8V hplR1d_8 hsvNxt8V hcu1_8 ht78B ht78A
        hss9 htm9 hvU09Lt hvU19Lt hnd9N hcu0_9 hfu09V ht69B ht69A hpwOk hlocOk hslide
        newWords 0 s5 w1 st3 o envLL bidNewLong fr7 (by omega) (.inl ⟨rfl, rfl⟩)
        (by simp only [envLL, evalOp,
              env_get_ne (nodup_ne_ds hndNlU (i := 6) (j := 0) rfl rfl (by decide)),
              env_get_ne (nodup_ne_ds hndNlU (i := 5) (j := 0) rfl rfl (by decide)),
              env_get_ne (nodup_ne_ds hndNlU (i := 4) (j := 0) rfl rfl (by decide))]; exact hNL0_slot)
        (by simp only [envLL, evalOp,
              env_get_ne (nodup_ne_ds hndNlU (i := 6) (j := 1) rfl rfl (by decide)),
              env_get_ne (nodup_ne_ds hndNlU (i := 5) (j := 1) rfl rfl (by decide)),
              env_get_ne (nodup_ne_ds hndNlU (i := 4) (j := 1) rfl rfl (by decide))]; exact hNL0_obj)
        (by rw [h7_ow]; simp only [envLL, evalOp, Int.toNat_natCast,
              env_get_ne (nodup_ne_ds hndNlU (i := 6) (j := 2) rfl rfl (by decide)),
              env_get_ne (nodup_ne_ds hndNlU (i := 5) (j := 2) rfl rfl (by decide)),
              env_get_ne (nodup_ne_ds hndNlU (i := 4) (j := 2) rfl rfl (by decide))]; exact hNL0_ow)
        (by simp only [envLL, evalOp, Std.TreeMap.getElem?_insert_self])
        hrelS5 hobj2 hwrObj0 hwrObj1 hldObj0 hldObj1 hckS5
        hcR0Lt5 hcR0_5 hcR1Lt5 hcR1_5 hcR2Lt5 hcSlLt5 hcSl5
        h510B rfl rfl rfl h510Pend
        (by change fr5_12.env.size = b.values.size; rw [succ_setVal_env_size, succ_setVal_env_size, h510Sz])
        (by change fr5_10.sessions = _; rw [h510Sess]; change fr5_5.sessions = _; rw [h55Sess]; exact h50SessEq)
        (by change fr5_10.borrows = _; rw [h510Bor]; change fr5_5.borrows = _; rw [h55Bor]; exact h50BorEq)
        h7_r0 h7_r1 h7_r2 h7_0 h7_spF ⟨oldWords, h7_ow⟩ hblksLL
    rw [h7_ow] at hEvOWL h6_ow; simp only [Int.toNat_natCast] at hEvOWL
    obtain ⟨s', w', st', frRet, hoRet, hrel', hck', hStepsTail, hRet⟩ :=
      dynStringStore_tailJoin_clear (rest := rest) (startClear := newWords) (vNewWords := vNewWords)
        info hperm hslot hOW hroots0 hroots2 hrt2Slot hent hspE hcod hpinE hn0CR2 hobjN0 hnf
        hbTJ hbTJP hbTJB hbTJT hprevSLNe hndTJ (.inr ⟨rfl, hEvNWL⟩) hEvSlotL hEvOWL
        hbCL hbCLP hbCLB hbCLT hbidClNe hndClU hbCB hbCBP hbCBB hbCBT hndCbU hbCD hbCDP hbCDB hbCDT
        hnb6 hnb10 hnb11 hnb12 hp10 hp11 hp12
        hss6 htm6 hvSc6Lt hvScF6Lt hnd6N hplR0_6 hfSc6V hplR2_6 hsvSc6V ht10_6B ht10_6A
        hss10 htm10 hvI10Lt hvIF10Lt hvLt10Lt hnd10N htuIF10 hplR2_10 hfI10V hl10V hr10V hcnd10V ht11B ht11A ht12B ht12A
        hss11 htm11 hv011Lt hvKey11Lt hvU011Lt hv111Lt hvI111Lt hvNxt11Lt hvNxtF11Lt hvU111Lt hnd11N htuI111
        hc0_11 hplR2a_11 hplEnt11B hplEnt11P hplEnt11Ty hsv0_11V hcu0_11 hc1_11 hplR2b_11 hl11V hr11V hfNxt11V
        hplR2c_11 hsvNxt11V hcu1_11 ht10_11B ht10_11A hss12 htm12 hvU012Lt hcu0_12 hlocOk
        hrelL hckL hcR0L hcR2LtL
        h6B h6Blk h6St h6W h6Pend h6Sz h6Sess h6Bor h6R0 h6R2 h6_0 h6_ow hblksTJ
    subst hoRet
    refine ⟨fun vals hs' heq => ?_, fun _ heq => (by cases heq)⟩
    cases heq
    exact ⟨s', w', frRet, hck', hTo7.trans (hStepsLoop.trans hStepsTail), hRet, rfl, hrel'⟩

/-- Executes `bOldJoin`/`nb3` (`MemSlice::len`, `len < 32`), short (`bNewShort`/`bShortStore`/`nb4`)
    or long (`bNewLong`/`longLoop`/`nb5`/`nb7..nb9`) branch, handling both `I.perm = false` (`.static`)
    and `I.perm = true` (followed by `dynStringStore_tailJoin_clear`). -/
private theorem dynStringStore_branches {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {f : HFunc} {gN : FuncId} {b : Body} {entry0 : EntryLocate} {payTy : TypeId}
    {slot oldWords len baseOff objBlk : Nat} {e : HeapEntry}
    {vSlot vSliceObj vOldWords vNewLen vLt32 vShortPw vMul2S vWordS vMul2L vHdrL vNewWords
     vIdxL vNextLPhi vCL vOffL vPwL vLocL vSlotIL vStartClear vIdxC vNextCPhi vLocC vSlotIC vC : Nat}
    {locTypL locTy : Fe.Sonatina.Ty}
    {lenU pwU wcU locU : String} {lenN pwN wcN : FuncId}
    {_bidOldShort _bidOldLong bidOldJoin bidNewShort bidShortMid prevShort bidShortStore
     bidNewLong bidLongLoop bidLongBody bidLongExit prevLongExit bidTailJoin
     bidClearLoop bidClearBody bidClearDone : Nat}
    {bOldJoin bNewShort bShortStore bNewLong bLongLoop bLongBody bTailJoin bClearLoop bClearBody bClearDone : HBlock}
    {nb3 nb4 nb5 nb6 nb7 nb8 nb9 nb10 nb11 nb12 : Block}
    {vSp vSpF pOldW vOldW vNewLenN : ValueId}
    {sid3_0 sid3_1 sid3_2 sid3_3 sid3_4 sid3_5 sid3_6 sid3_7 sid3_8 sid3_9 : Nat}
    {vMS3 vLenU3 vLen256_3 vZ0_3 vZ1_3 v32_3 vLt3 : ValueId}
    {fOld3 sc3 fL256_3 fZ0_3 svZ3 l3_1 r3_1 cnd3 : Fe.IR.Operand}
    {plSp3 plR0_3 : Fe.IR.Place} {csL3 : String} {aL3 : Array Fe.IR.Operand} {eL3 : Array Fe.IR.EffectArg}
    {toTy3 : TypeId} {c0_3 c32_3 : SConst} {t4_3 t5_3 : Fe.IR.Successor}
    {sid4_0 sid4_1 sid4_2 sid4_3 sid4_4 sid4_5 sid4_6 sid4_7 sid4_8 sid4_9 : Nat}
    {v0_4 vMS4 vPw4 v2_4 vMul4 vOr4 vU0_4 vU1_4 : ValueId}
    {c0_4 c2_4 cu0_4 : SConst} {plSp4 plS0_4 : Fe.IR.Place}
    {csP4 : String} {aP4 : Array Fe.IR.Operand} {eP4 : Array Fe.IR.EffectArg}
    {l4_1 r4_1 l4_2 r4_2 svOr4 fu0_4 : Fe.IR.Operand} {t6_4 : Fe.IR.Successor}
    {sid5_0 sid5_1 sid5_2 sid5_3 sid5_4 sid5_5 sid5_6 sid5_7 sid5_8 sid5_9 sid5_10 sid5_11 sid5_12 : Nat}
    {v2_5 vMul5 v1_5 vHdr5 vU0_5 vNw5 vNwF5 vU1_5 v0_5 v0F_5 : ValueId}
    {c2_5 c1_5 cu0_5 cu1_5 c0_5 : SConst} {plS0_5 plR0_5 plR1_5 : Fe.IR.Place}
    {l5_1 r5_1 l5_2 r5_2 svHdr5 fNw5 svNw5 f0_5 sv0_5 : Fe.IR.Operand}
    {csW5 : String} {aW5 : Array Fe.IR.Operand} {eW5 : Array Fe.IR.EffectArg} {t7_5 : Fe.IR.Successor}
    {sid6_0 sid6_1 sid6_2 : Nat} {vSc6 vScF6 : ValueId}
    {plR0_6 plR2_6 : Fe.IR.Place} {md6 : ReadMode} {fSc6 svSc6 : Fe.IR.Operand} {t10_6 : Fe.IR.Successor}
    {sid7_0 sid7_1 sid7_2 sid7_3 : Nat} {vI7 vIF7 vNw7 vLt7 : ValueId}
    {plR1_7 plR0_7 : Fe.IR.Place} {md7a md7b : ReadMode} {fI7 l7 r7 cnd7 : Fe.IR.Operand} {t8 t9 : Fe.IR.Successor}
    {sid8_0 sid8_1 sid8_2 sid8_3 sid8_4 sid8_5 sid8_6 sid8_7 sid8_8 sid8_9 sid8_10 sid8_11 sid8_12 sid8_13 sid8_14 : Nat}
    {vI0_8 vIF0_8 v32_8 vOff_8 vMS_8 vPw_8 vKey_8 vU0_8 v1_8 vI1_8 vNxt_8 vNxtF_8 vU1_8 : ValueId}
    {c32_8 cu0_8 c1_8 cu1_8 : SConst}
    {plR1a_8 plSp_8 plR1b_8 plEnt_8 plR1c_8 plR1d_8 : Fe.IR.Place} {md8a md8b md8c : ReadMode}
    {fI0_8 l8_1 r8_1 svPw_8 l8_2 r8_2 fNxt_8 svNxt_8 : Fe.IR.Operand}
    {csPw_8 : String} {aPw_8 : Array Fe.IR.Operand} {ePw_8 : Array Fe.IR.EffectArg} {t7_8 : Fe.IR.Successor}
    {sid9_0 sid9_1 sid9_2 : Nat} {vU0_9 vU1_9 : ValueId} {cu0_9 : SConst} {fu0_9 : Fe.IR.Operand} {t6_9 : Fe.IR.Successor}
    {sid10_0 sid10_1 sid10_2 : Nat} {vI10 vIF10 vLt10 : ValueId}
    {plR2_10 : Fe.IR.Place} {md10 : ReadMode} {fI10 l10 r10 cnd10 : Fe.IR.Operand} {t11 t12 : Fe.IR.Successor}
    {sid11_0 sid11_1 sid11_2 sid11_3 sid11_4 sid11_5 sid11_6 sid11_7 sid11_8 sid11_9 : Nat}
    {v0_11 vKey11 vU0_11 v1_11 vI1_11 vNxt11 vNxtF11 vU1_11 : ValueId}
    {c0_11 cu0_11 c1_11 cu1_11 : SConst}
    {plR2a_11 plEnt11 plR2b_11 plR2c_11 : Fe.IR.Place} {md11a md11b : ReadMode}
    {sv0_11 l11 r11 fNxt11 svNxt11 : Fe.IR.Operand} {t10_11 : Fe.IR.Successor}
    {sid12_0 : Nat} {vU0_12 : ValueId} {cu0_12 : SConst}
    {rt0 rt1 rt2 : RootInfo} {cR0 cR1 cR2 cSl n0 : Nat} {G : W} {s0 s2 : InterpState} {w : World}
    {st2 : Fe.Sonatina.H.State} {boOj : BOut} {o : FOut} {envOj : HEnv} {fr3 : Frame} {suspSpan : Frame} {rest : List Frame}
    (info : SolStringStorageInfo P b 0 payTy)
    (hslot : slot < 2 ^ 256) (hOW : oldWords < 2 ^ 256)
    (he : e ∈ G.heap) (hfit : baseOff + len ≤ e.len)
    (hwrE : ∀ j < len, Written G e.block (baseOff + j))
    (hbaseOff : baseOff + len < 2 ^ 256)
    (hlenEnc : 32 + ((len + 31) / 32) * 32 < 2 ^ 256)
    (hbud : G.req0 + G.spent + 64 < heapBudget)
    (hroots0 : b.roots[0]? = some rt0) (hrt0Slot : isRootSlot rt0 = true)
    (hroots1 : b.roots[1]? = some rt1) (hrt1Slot : isRootSlot rt1 = true)
    (hroots2 : b.roots[2]? = some rt2) (hrt2Slot : isRootSlot rt2 = true)
    (hent : b.entries.find? (·.collection == payTy) = some entry0)
    (hspE : entry0.space = some .storage) (hcod : entry0.codec = none)
    (hpinE : P.types[entry0.entryTy]?.map (·.pinned) = some none)
    (hn0CR0 : n0 ≤ cR0) (hn0CR1 : n0 ≤ cR1) (hn0CR2 : n0 ≤ cR2)
    (hcR0Ne1 : cR0 ≠ cR1) (hcR2Ne1 : cR2 ≠ cR1) (hcSlNe0 : cSl ≠ cR0) (hcSlNe1 : cSl ≠ cR1)
    (hobjN0 : ∀ e' ∈ G.objs, e'.cell < n0)
    (hcapSpF : hasCapTargetDS P b vSpF = true)
    (hnf : NoFlags b)
    -- U blocks from bOldJoin onward
    (hbOjB : bOldJoin.body =
      [⟨[(vNewLen, .int 256)], .base (.call lenU [.var vSliceObj])⟩,
       ⟨[(vLt32, .int 1)], .base (.cmp .lt (.var vNewLen) (.imm 256 32))⟩])
    (hbOjT : bOldJoin.term = .base (.br (.var vLt32) bidNewShort bidNewLong))
    (hndOjU : [vSlot, vSliceObj, vOldWords, vNewLen, vLt32].Nodup)
    (hbNS : f.block? bidNewShort = some bNewShort) (hbNSP : bNewShort.phis = [])
    (hbNSB : bNewShort.body = [⟨[(vShortPw, .int 256)], .base (.call pwU [.var vSliceObj, .imm 256 0])⟩])
    (hbNST : bNewShort.term = .base (.jump bidShortMid))
    (hndNsU : [vSlot, vSliceObj, vOldWords, vNewLen, vShortPw].Nodup)
    (hskipShort : skipEmptyJumps f 8 bidNewShort bidShortMid = some (prevShort, bidShortStore))
    (hbSS : f.block? bidShortStore = some bShortStore) (hbSSP : bShortStore.phis = [])
    (hbSSB : bShortStore.body =
      [⟨[(vMul2S, .int 256)], .base (.bin .mul (.var vNewLen) (.imm 256 2))⟩,
       ⟨[(vWordS, .int 256)], .base (.bin .or (.var vShortPw) (.var vMul2S))⟩,
       ⟨[], .base (.evm .sstore [.var vSlot, .var vWordS])⟩])
    (hbSST : bShortStore.term = .base (.jump bidTailJoin))
    (hndSsU : [vSlot, vOldWords, vNewLen, vShortPw, vMul2S, vWordS].Nodup)
    (hbNL : f.block? bidNewLong = some bNewLong) (hbNLP : bNewLong.phis = [])
    (hbNLB : bNewLong.body =
      [⟨[(vMul2L, .int 256)], .base (.bin .mul (.var vNewLen) (.imm 256 2))⟩,
       ⟨[(vHdrL, .int 256)], .base (.bin .add (.var vMul2L) (.imm 256 1))⟩,
       ⟨[], .base (.evm .sstore [.var vSlot, .var vHdrL])⟩,
       ⟨[(vNewWords, .int 256)], .base (.call wcU [.var vNewLen])⟩])
    (hbNLT : bNewLong.term = .base (.jump bidLongLoop))
    (hndNlU : [vSlot, vSliceObj, vOldWords, vNewLen, vMul2L, vHdrL, vNewWords].Nodup)
    (hbLL : f.block? bidLongLoop = some bLongLoop)
    (hbLLP : bLongLoop.phis = [⟨vIdxL, .int 256, [(.imm 256 0, bidNewLong), (.var vNextLPhi, bidLongBody)]⟩])
    (hbLLB : bLongLoop.body = [⟨[(vCL, .int 1)], .base (.cmp .lt (.var vIdxL) (.var vNewWords))⟩])
    (hbLLT : bLongLoop.term = .base (.br (.var vCL) bidLongBody bidLongExit))
    (hbidLlNe : bidNewLong ≠ bidLongBody)
    (hndLlU : [vSlot, vSliceObj, vOldWords, vNewWords, vIdxL, vCL].Nodup)
    (hbLB : f.block? bidLongBody = some bLongBody) (hbLBP : bLongBody.phis = [])
    (hbLBB : bLongBody.body =
      [⟨[(vOffL, .int 256)], .base (.bin .mul (.var vIdxL) (.imm 256 32))⟩,
       ⟨[(vPwL, .int 256)], .base (.call pwU [.var vSliceObj, .var vOffL])⟩,
       ⟨[(vLocL, locTypL)], .base (.call locU [.var vSlot, .var vSlot, .var vIdxL])⟩,
       ⟨[(vSlotIL, .int 256)], .extractConst (.var vLocL) 0⟩,
       ⟨[], .base (.evm .sstore [.var vSlotIL, .var vPwL])⟩,
       ⟨[(vNextLPhi, .int 256)], .base (.bin .add (.var vIdxL) (.imm 256 1))⟩])
    (hbLBT : bLongBody.term = .base (.jump bidLongLoop))
    (hndLbU : [vSlot, vSliceObj, vOldWords, vNewWords, vIdxL, vOffL, vPwL, vLocL, vSlotIL, vNextLPhi].Nodup)
    (hskipLong : skipEmptyJumps f 8 bidLongLoop bidLongExit = some (prevLongExit, bidTailJoin))
    (hbTJ : f.block? bidTailJoin = some bTailJoin)
    (hbTJP : bTailJoin.phis = [⟨vStartClear, .int 256, [(.imm 256 0, bidShortStore), (.var vNewWords, prevLongExit)]⟩] ∨
             bTailJoin.phis = [⟨vStartClear, .int 256, [(.var vNewWords, prevLongExit), (.imm 256 0, bidShortStore)]⟩])
    (hbTJB : bTailJoin.body = []) (hbTJT : bTailJoin.term = .base (.jump bidClearLoop))
    (hprevSLNe : bidShortStore ≠ prevLongExit) (hndTJ : [vSlot, vOldWords, vStartClear].Nodup)
    (hbCL : f.block? bidClearLoop = some bClearLoop)
    (hbCLP : bClearLoop.phis = [⟨vIdxC, .int 256, [(.var vStartClear, bidTailJoin), (.var vNextCPhi, bidClearBody)]⟩])
    (hbCLB : bClearLoop.body = [⟨[(vC, .int 1)], .base (.cmp .lt (.var vIdxC) (.var vOldWords))⟩])
    (hbCLT : bClearLoop.term = .base (.br (.var vC) bidClearBody bidClearDone))
    (hbidClNe : bidTailJoin ≠ bidClearBody)
    (hndClU : [vSlot, vOldWords, vStartClear, vIdxC, vC].Nodup)
    (hbCB : f.block? bidClearBody = some bClearBody) (hbCBP : bClearBody.phis = [])
    (hbCBB : bClearBody.body =
      [⟨[(vLocC, locTy)],
         .base (.call locU [.var vSlot, .var vSlot, .var vIdxC])⟩,
       ⟨[(vSlotIC, .int 256)], .extractConst (.var vLocC) 0⟩,
       ⟨[], .base (.evm .sstore [.var vSlotIC, .imm 256 0])⟩,
       ⟨[(vNextCPhi, .int 256)], .base (.bin .add (.var vIdxC) (.imm 256 1))⟩])
    (hbCBT : bClearBody.term = .base (.jump bidClearLoop))
    (hndCbU : [vSlot, vOldWords, vIdxC, vLocC, vSlotIC, vNextCPhi].Nodup)
    (hbCD : f.block? bidClearDone = some bClearDone)
    (hbCDP : bClearDone.phis = []) (hbCDB : bClearDone.body = []) (hbCDT : bClearDone.term = .base (.ret []))
    -- N blocks nb3..nb12
    (hnb3 : b.blocks[3]? = some nb3) (hnb4 : b.blocks[4]? = some nb4) (hnb5 : b.blocks[5]? = some nb5)
    (hnb6 : b.blocks[6]? = some nb6) (hnb7 : b.blocks[7]? = some nb7) (hnb8 : b.blocks[8]? = some nb8)
    (hnb9 : b.blocks[9]? = some nb9) (hnb10 : b.blocks[10]? = some nb10) (hnb11 : b.blocks[11]? = some nb11)
    (hnb12 : b.blocks[12]? = some nb12)
    (hp4 : nb4.params = #[]) (hp5 : nb5.params = #[]) (hp6 : nb6.params = #[]) (hp7 : nb7.params = #[])
    (hp8 : nb8.params = #[]) (hp9 : nb9.params = #[]) (hp10 : nb10.params = #[]) (hp11 : nb11.params = #[]) (hp12 : nb12.params = #[])
    (hss3 : nb3.statements.toList =
      [⟨sid3_0, .define vOldW (.forward fOld3)⟩, ⟨sid3_1, .define vMS3 (.makeView plSp3 .read)⟩,
       ⟨sid3_2, .define vLenU3 (.call csL3 lenN aL3 eL3)⟩, ⟨sid3_3, .define vLen256_3 (.scalarCast sc3 toTy3)⟩,
       ⟨sid3_4, .define vNewLenN (.forward fL256_3)⟩, ⟨sid3_5, .define vZ0_3 (.const c0_3)⟩,
       ⟨sid3_6, .define vZ1_3 (.forward fZ0_3)⟩, ⟨sid3_7, .store plR0_3 svZ3⟩,
       ⟨sid3_8, .define v32_3 (.const c32_3)⟩, ⟨sid3_9, .define vLt3 (.binary (.comp .lt) l3_1 r3_1)⟩])
    (htm3 : nb3.terminator = .branch cnd3 t4_3 t5_3)
    (hvOldWLt : vOldW < b.values.size) (hvMS3Lt : vMS3 < b.values.size) (hvLenU3Lt : vLenU3 < b.values.size)
    (hvLen256Lt : vLen256_3 < b.values.size) (hvNewLenLt : vNewLenN < b.values.size)
    (hvZ03Lt : vZ0_3 < b.values.size) (hvZ13Lt : vZ1_3 < b.values.size) (hv323Lt : v32_3 < b.values.size) (hvLt3Lt : vLt3 < b.values.size)
    (hnd3N : [0, vSp, vSpF, pOldW, vOldW, vMS3, vLenU3, vLen256_3, vNewLenN, vZ0_3, vZ1_3, v32_3, vLt3].Nodup)
    (htuLenU3 : isU256Val P b vLenU3 = true) (htoTy3 : isIntTy P toTy3 256 false = true)
    (htuNewLen : isU256Val P b vNewLenN = true)
    (hfOld3V : fOld3.value = pOldW) (hplSp3 : plSp3.base = .capabilityTarget vSpF ∧ plSp3.path = #[])
    (haL3 : callArgsIs aL3 eL3 [vMS3] = true) (hsc3V : sc3.value = vLenU3) (hfL256V : fL256_3.value = vLen256_3)
    (hc03 : sconstInt? P c0_3 = some 0) (hfZ03V : fZ0_3.value = vZ0_3)
    (hplR03 : plR0_3.base = .root 0 ∧ plR0_3.path = #[]) (hsvZ3V : svZ3.value = vZ1_3)
    (hc323 : sconstInt? P c32_3 = some 32) (hl31V : l3_1.value = vNewLenN) (hr31V : r3_1.value = v32_3)
    (hcnd3V : cnd3.value = vLt3) (ht43B : t4_3.block = 4) (ht43A : t4_3.args = #[]) (ht53B : t5_3.block = 5) (ht53A : t5_3.args = #[])
    (hss4 : nb4.statements.toList =
      [⟨sid4_0, .define v0_4 (.const c0_4)⟩, ⟨sid4_1, .define vMS4 (.makeView plSp4 .read)⟩,
       ⟨sid4_2, .define vPw4 (.call csP4 pwN aP4 eP4)⟩, ⟨sid4_3, .end vSp⟩,
       ⟨sid4_4, .define v2_4 (.const c2_4)⟩, ⟨sid4_5, .define vMul4 (.binary (.mul .wrapping) l4_1 r4_1)⟩,
       ⟨sid4_6, .define vOr4 (.binary .bitOr l4_2 r4_2)⟩, ⟨sid4_7, .store plS0_4 svOr4⟩,
       ⟨sid4_8, .define vU0_4 (.const cu0_4)⟩, ⟨sid4_9, .define vU1_4 (.forward fu0_4)⟩])
    (htm4 : nb4.terminator = .goto t6_4)
    (hv04Lt : v0_4 < b.values.size) (hvMS4Lt : vMS4 < b.values.size) (hvPw4Lt : vPw4 < b.values.size)
    (hv24Lt : v2_4 < b.values.size) (hvMul4Lt : vMul4 < b.values.size) (hvOr4Lt : vOr4 < b.values.size)
    (hvU04Lt : vU0_4 < b.values.size) (hvU14Lt : vU1_4 < b.values.size)
    (hnd4N : [0, vSp, vSpF, vOldW, vNewLenN, v0_4, vMS4, vPw4, v2_4, vMul4, vOr4, vU0_4, vU1_4].Nodup)
    (htuPw4 : isU256Val P b vPw4 = true)
    (hc04 : sconstInt? P c0_4 = some 0) (hplSp4 : plSp4.base = .capabilityTarget vSpF ∧ plSp4.path = #[])
    (haP4 : callArgsIs aP4 eP4 [vMS4, v0_4] = true)
    (hc24 : sconstInt? P c2_4 = some 2) (hl41V : l4_1.value = vNewLenN) (hr41V : r4_1.value = v2_4)
    (hl42V : l4_2.value = vPw4) (hr42V : r4_2.value = vMul4)
    (hplS04B : plS0_4.base = .capabilityTarget 0) (hplS04P : plS0_4.path.toList = [.field 0, .field 0])
    (hplS04Ty : isIntTy P plS0_4.ty 256 false = true) (hsvOr4V : svOr4.value = vOr4)
    (hcu04 : sconstUnitIs cu0_4 = true) (hfu04V : fu0_4.value = vU0_4) (ht64B : t6_4.block = 6) (ht64A : t6_4.args = #[])
    (hss5 : nb5.statements.toList =
      [⟨sid5_0, .define v2_5 (.const c2_5)⟩, ⟨sid5_1, .define vMul5 (.binary (.mul .wrapping) l5_1 r5_1)⟩,
       ⟨sid5_2, .define v1_5 (.const c1_5)⟩, ⟨sid5_3, .define vHdr5 (.binary (.add .wrapping) l5_2 r5_2)⟩,
       ⟨sid5_4, .store plS0_5 svHdr5⟩, ⟨sid5_5, .define vU0_5 (.const cu0_5)⟩,
       ⟨sid5_6, .define vNw5 (.call csW5 wcN aW5 eW5)⟩, ⟨sid5_7, .define vNwF5 (.forward fNw5)⟩,
       ⟨sid5_8, .store plR0_5 svNw5⟩, ⟨sid5_9, .define vU1_5 (.const cu1_5)⟩,
       ⟨sid5_10, .define v0_5 (.const c0_5)⟩, ⟨sid5_11, .define v0F_5 (.forward f0_5)⟩,
       ⟨sid5_12, .store plR1_5 sv0_5⟩])
    (htm5 : nb5.terminator = .goto t7_5)
    (hv25Lt : v2_5 < b.values.size) (hvMul5Lt : vMul5 < b.values.size) (hv15Lt : v1_5 < b.values.size)
    (hvHdr5Lt : vHdr5 < b.values.size) (hvU05Lt : vU0_5 < b.values.size) (hvNw5Lt : vNw5 < b.values.size)
    (hvNwF5Lt : vNwF5 < b.values.size) (hvU15Lt : vU1_5 < b.values.size) (hv05Lt : v0_5 < b.values.size) (hv0F5Lt : v0F_5 < b.values.size)
    (hnd5N : [0, vSp, vSpF, vOldW, vNewLenN, v2_5, vMul5, v1_5, vHdr5, vU0_5, vNw5, vNwF5, vU1_5, v0_5, v0F_5].Nodup)
    (htuMul5 : isU256Val P b vMul5 = true)
    (hc25 : sconstInt? P c2_5 = some 2) (hl51V : l5_1.value = vNewLenN) (hr51V : r5_1.value = v2_5)
    (hc15 : sconstInt? P c1_5 = some 1) (hl52V : l5_2.value = vMul5) (hr52V : r5_2.value = v1_5)
    (hplS05B : plS0_5.base = .capabilityTarget 0) (hplS05P : plS0_5.path.toList = [.field 0, .field 0])
    (hplS05Ty : isIntTy P plS0_5.ty 256 false = true) (hsvHdr5V : svHdr5.value = vHdr5)
    (hcu05 : sconstUnitIs cu0_5 = true) (haW5 : callArgsIs aW5 eW5 [vNewLenN] = true) (hfNw5V : fNw5.value = vNw5)
    (hplR05 : plR0_5.base = .root 0 ∧ plR0_5.path = #[]) (hsvNw5V : svNw5.value = vNwF5)
    (hcu15 : sconstUnitIs cu1_5 = true) (hc05 : sconstInt? P c0_5 = some 0) (hf05V : f0_5.value = v0_5)
    (hplR15 : plR1_5.base = .root 1 ∧ plR1_5.path = #[]) (hsv05V : sv0_5.value = v0F_5)
    (ht75B : t7_5.block = 7) (ht75A : t7_5.args = #[])
    (hss6 : nb6.statements.toList = [⟨sid6_0, .define vSc6 (.load plR0_6 md6)⟩, ⟨sid6_1, .define vScF6 (.forward fSc6)⟩, ⟨sid6_2, .store plR2_6 svSc6⟩])
    (htm6 : nb6.terminator = .goto t10_6)
    (hvSc6Lt : vSc6 < b.values.size) (hvScF6Lt : vScF6 < b.values.size) (hnd6N : [0, vOldW, vSc6, vScF6].Nodup)
    (hplR0_6 : plR0_6.base = .root 0 ∧ plR0_6.path = #[]) (hfSc6V : fSc6.value = vSc6)
    (hplR2_6 : plR2_6.base = .root 2 ∧ plR2_6.path = #[]) (hsvSc6V : svSc6.value = vScF6) (ht10_6B : t10_6.block = 10) (ht10_6A : t10_6.args = #[])
    (hss7 : nb7.statements.toList = [⟨sid7_0, .define vI7 (.load plR1_7 md7a)⟩, ⟨sid7_1, .define vIF7 (.forward fI7)⟩, ⟨sid7_2, .define vNw7 (.load plR0_7 md7b)⟩, ⟨sid7_3, .define vLt7 (.binary (.comp .lt) l7 r7)⟩])
    (htm7 : nb7.terminator = .branch cnd7 t8 t9)
    (hvI7Lt : vI7 < b.values.size) (hvIF7Lt : vIF7 < b.values.size) (hvNw7Lt : vNw7 < b.values.size) (hvLt7Lt : vLt7 < b.values.size)
    (hnd7N : [0, vSp, vSpF, vOldW, vI7, vIF7, vNw7, vLt7].Nodup) (htuIF7 : isU256Val P b vIF7 = true)
    (hplR1_7 : plR1_7.base = .root 1 ∧ plR1_7.path = #[]) (hfI7V : fI7.value = vI7)
    (hplR0_7 : plR0_7.base = .root 0 ∧ plR0_7.path = #[]) (hl7V : l7.value = vIF7) (hr7V : r7.value = vNw7)
    (hcnd7V : cnd7.value = vLt7) (ht8B : t8.block = 8) (ht8A : t8.args = #[]) (ht9B : t9.block = 9) (ht9A : t9.args = #[])
    (hss8 : nb8.statements.toList =
      [⟨sid8_0, .define vI0_8 (.load plR1a_8 md8a)⟩, ⟨sid8_1, .define vIF0_8 (.forward fI0_8)⟩,
       ⟨sid8_2, .define v32_8 (.const c32_8)⟩, ⟨sid8_3, .define vOff_8 (.binary (.mul .wrapping) l8_1 r8_1)⟩,
       ⟨sid8_4, .define vMS_8 (.makeView plSp_8 .read)⟩, ⟨sid8_5, .define vPw_8 (.call csPw_8 pwN aPw_8 ePw_8)⟩,
       ⟨sid8_6, .define vKey_8 (.load plR1b_8 md8b)⟩, ⟨sid8_7, .store plEnt_8 svPw_8⟩,
       ⟨sid8_8, .define vU0_8 (.const cu0_8)⟩, ⟨sid8_9, .define v1_8 (.const c1_8)⟩,
       ⟨sid8_10, .define vI1_8 (.load plR1c_8 md8c)⟩, ⟨sid8_11, .define vNxt_8 (.binary (.add .wrapping) l8_2 r8_2)⟩,
       ⟨sid8_12, .define vNxtF_8 (.forward fNxt_8)⟩, ⟨sid8_13, .store plR1d_8 svNxt_8⟩, ⟨sid8_14, .define vU1_8 (.const cu1_8)⟩])
    (htm8 : nb8.terminator = .goto t7_8)
    (hvI08Lt : vI0_8 < b.values.size) (hvIF08Lt : vIF0_8 < b.values.size) (hv328Lt : v32_8 < b.values.size)
    (hvOff8Lt : vOff_8 < b.values.size) (hvMS8Lt : vMS_8 < b.values.size) (hvPw8Lt : vPw_8 < b.values.size)
    (hvKey8Lt : vKey_8 < b.values.size) (hvU08Lt : vU0_8 < b.values.size) (hv18Lt : v1_8 < b.values.size)
    (hvI18Lt : vI1_8 < b.values.size) (hvNxt8Lt : vNxt_8 < b.values.size) (hvNxtF8Lt : vNxtF_8 < b.values.size) (hvU18Lt : vU1_8 < b.values.size)
    (hnd8N : [0, vSp, vSpF, vOldW, vI0_8, vIF0_8, v32_8, vOff_8, vMS_8, vPw_8, vKey_8, vU0_8, v1_8, vI1_8, vNxt_8, vNxtF_8, vU1_8].Nodup)
    (htuIF08 : isU256Val P b vIF0_8 = true) (htuI18 : isU256Val P b vI1_8 = true)
    (hplR1a_8 : plR1a_8.base = .root 1 ∧ plR1a_8.path = #[]) (hfI08V : fI0_8.value = vI0_8)
    (hc32_8 : sconstInt? P c32_8 = some 32) (hl81V : l8_1.value = vIF0_8) (hr81V : r8_1.value = v32_8)
    (hplSp_8 : plSp_8.base = .capabilityTarget vSpF ∧ plSp_8.path = #[]) (haPw8 : callArgsIs aPw_8 ePw_8 [vMS_8, vOff_8] = true)
    (hplR1b_8 : plR1b_8.base = .root 1 ∧ plR1b_8.path = #[])
    (hplEnt8B : plEnt_8.base = .capabilityTarget 0) (hplEnt8P : plEnt_8.path.toList = [.field 0, .entry vKey_8])
    (hplEnt8Ty : isIntTy P plEnt_8.ty 256 false = true) (hsvPw8V : svPw_8.value = vPw_8)
    (hcu0_8 : sconstUnitIs cu0_8 = true) (hc1_8 : sconstInt? P c1_8 = some 1)
    (hplR1c_8 : plR1c_8.base = .root 1 ∧ plR1c_8.path = #[])
    (hl82V : l8_2.value = vI1_8) (hr82V : r8_2.value = v1_8) (hfNxt8V : fNxt_8.value = vNxt_8)
    (hplR1d_8 : plR1d_8.base = .root 1 ∧ plR1d_8.path = #[]) (hsvNxt8V : svNxt_8.value = vNxtF_8)
    (hcu1_8 : sconstUnitIs cu1_8 = true) (ht78B : t7_8.block = 7) (ht78A : t7_8.args = #[])
    (hss9 : nb9.statements.toList = [⟨sid9_0, .end vSp⟩, ⟨sid9_1, .define vU0_9 (.const cu0_9)⟩, ⟨sid9_2, .define vU1_9 (.forward fu0_9)⟩])
    (htm9 : nb9.terminator = .goto t6_9)
    (hvU09Lt : vU0_9 < b.values.size) (hvU19Lt : vU1_9 < b.values.size) (hnd9N : [0, vOldW, vU0_9, vU1_9].Nodup)
    (hcu0_9 : sconstUnitIs cu0_9 = true) (hfu09V : fu0_9.value = vU0_9) (ht69B : t6_9.block = 6) (ht69A : t6_9.args = #[])
    (hss10 : nb10.statements.toList = [⟨sid10_0, .define vI10 (.load plR2_10 md10)⟩, ⟨sid10_1, .define vIF10 (.forward fI10)⟩, ⟨sid10_2, .define vLt10 (.binary (.comp .lt) l10 r10)⟩])
    (htm10 : nb10.terminator = .branch cnd10 t11 t12)
    (hvI10Lt : vI10 < b.values.size) (hvIF10Lt : vIF10 < b.values.size) (hvLt10Lt : vLt10 < b.values.size)
    (hnd10N : [0, vOldW, vI10, vIF10, vLt10].Nodup) (htuIF10 : isU256Val P b vIF10 = true)
    (hplR2_10 : plR2_10.base = .root 2 ∧ plR2_10.path = #[]) (hfI10V : fI10.value = vI10)
    (hl10V : l10.value = vIF10) (hr10V : r10.value = vOldW) (hcnd10V : cnd10.value = vLt10)
    (ht11B : t11.block = 11) (ht11A : t11.args = #[]) (ht12B : t12.block = 12) (ht12A : t12.args = #[])
    (hss11 : nb11.statements.toList =
      [⟨sid11_0, .define v0_11 (.const c0_11)⟩, ⟨sid11_1, .define vKey11 (.load plR2a_11 md11a)⟩,
       ⟨sid11_2, .store plEnt11 sv0_11⟩, ⟨sid11_3, .define vU0_11 (.const cu0_11)⟩,
       ⟨sid11_4, .define v1_11 (.const c1_11)⟩, ⟨sid11_5, .define vI1_11 (.load plR2b_11 md11b)⟩,
       ⟨sid11_6, .define vNxt11 (.binary (.add .wrapping) l11 r11)⟩, ⟨sid11_7, .define vNxtF11 (.forward fNxt11)⟩,
       ⟨sid11_8, .store plR2c_11 svNxt11⟩, ⟨sid11_9, .define vU1_11 (.const cu1_11)⟩])
    (htm11 : nb11.terminator = .goto t10_11)
    (hv011Lt : v0_11 < b.values.size) (hvKey11Lt : vKey11 < b.values.size) (hvU011Lt : vU0_11 < b.values.size)
    (hv111Lt : v1_11 < b.values.size) (hvI111Lt : vI1_11 < b.values.size) (hvNxt11Lt : vNxt11 < b.values.size)
    (hvNxtF11Lt : vNxtF11 < b.values.size) (hvU111Lt : vU1_11 < b.values.size)
    (hnd11N : [0, vOldW, v0_11, vKey11, vU0_11, v1_11, vI1_11, vNxt11, vNxtF11, vU1_11].Nodup)
    (htuI111 : isU256Val P b vI1_11 = true) (hc0_11 : sconstInt? P c0_11 = some 0)
    (hplR2a_11 : plR2a_11.base = .root 2 ∧ plR2a_11.path = #[])
    (hplEnt11B : plEnt11.base = .capabilityTarget 0) (hplEnt11P : plEnt11.path.toList = [.field 0, .entry vKey11])
    (hplEnt11Ty : isIntTy P plEnt11.ty 256 false = true) (hsv0_11V : sv0_11.value = v0_11)
    (hcu0_11 : sconstUnitIs cu0_11 = true) (hc1_11 : sconstInt? P c1_11 = some 1)
    (hplR2b_11 : plR2b_11.base = .root 2 ∧ plR2b_11.path = #[])
    (hl11V : l11.value = vI1_11) (hr11V : r11.value = v1_11) (hfNxt11V : fNxt11.value = vNxt11)
    (hplR2c_11 : plR2c_11.base = .root 2 ∧ plR2c_11.path = #[]) (hsvNxt11V : svNxt11.value = vNxtF11)
    (hcu1_11 : sconstUnitIs cu1_11 = true) (ht10_11B : t10_11.block = 10) (ht10_11A : t10_11.args = #[])
    (hss12 : nb12.statements.toList = [⟨sid12_0, .define vU0_12 (.const cu0_12)⟩])
    (htm12 : nb12.terminator = .return none)
    (hvU012Lt : vU0_12 < b.values.size) (hcu0_12 : sconstUnitIs cu0_12 = true)
    -- Callees + slide
    (hlenOk : memSliceFieldOk P S.module 1 lenU lenN = true)
    (hpwOk : payloadWordOk P S.module pwU pwN = true)
    (hwcOk : wordCountOk P S.module wcU wcN = true)
    (hlocOk : payloadLocateOk P S.module locU entry0.locate = true)
    (hslide : ∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
      cEnd.pending = some ⟨.slide, #[]⟩ → NoFlags cEnd.body →
      (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
      Steps P (specHost regionLen creations) I ⟨suspSpan :: cEnd :: restE⟩ sE wE
        ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE)
    -- Entry state at bOldJoin / nb3
    (hrel : StRel G s2 w st2) (hck : CellsKeep n0 s0 s2 G G)
    (hobj2 : ObjBlock st2 objBlk 64)
    (hwrObj0 : (st2.cellsAt objBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hwrObj1 : (st2.cellsAt objBlk 32 32).all Fe.Sonatina.H.MByte.written = true)
    (hldObj0 : st2.load objBlk 0 (.int 256) = some (.ptr e.block baseOff))
    (hldObj1 : st2.load objBlk 32 (.int 256) = some (.int 256 len))
    (hcR0Lt : cR0 < s2.cells.size) (hcR1Lt : cR1 < s2.cells.size) (hcR2Lt : cR2 < s2.cells.size)
    (hcSlLt : cSl < s2.cells.size) (hcSl : s2.cells[cSl]? = some (some (.agg #[.ptr (e.addr + baseOff), .int len])))
    (hEvSlot : envOj[vSlot]? = some (.int 256 slot))
    (hEvObj : envOj[vSliceObj]? = some (.ptr objBlk 0))
    (hEvOW : envOj[vOldWords]? = some (.int 256 oldWords))
    (hresOj : match boOj with
      | .cont env' st' =>
        (∃ d, stepTerm I env' st' bOldJoin.term = .goto d ∧ ExecBlocks S I f env' (some bidOldJoin) d st' o) ∨
        (∃ vs, stepTerm I env' st' bOldJoin.term = .ret vs ∧ o = .ret vs st') ∨
        (∃ out, stepTerm I env' st' bOldJoin.term = .halt out ∧ o = .halt out)
      | .halt out => o = .halt out)
    (hbmOj : ExecBody S I envOj bOldJoin.body st2 boOj)
    (h3F : fr3.func = gN) (h3B : fr3.body = b) (h3Blk : fr3.block = 3) (h3St : fr3.stmt = 0)
    (h3W : fr3.work = []) (h3Pend : fr3.pending = none) (h3Sz : fr3.env.size = b.values.size)
    (h3Sess : fr3.sessions = #[(vSp, suspSpan, #[])]) (h3Bor : fr3.borrows = #[])
    (h3R0 : fr3.roots[0]? = some (some (.cell cR0 [])))
    (h3R1 : fr3.roots[1]? = some (some (.cell cR1 [])))
    (h3R2 : fr3.roots[2]? = some (some (.cell cR2 [])))
    (h3_0 : fr3.env[0]? = some (some (.ref (.host .storage slot none))))
    (h3_spF : fr3.env[vSpF]? = some (some (.ref (.cell cSl []))))
    (h3_pOW : fr3.env[pOldW]? = some (some (.int oldWords))) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ s' w' frRet,
        CellsKeep n0 s0 s' G G ∧
        Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s2 w ⟨frRet :: rest⟩ s' w' ∧
        AtReturn frRet unitValue ∧ vals = [] ∧ StRel G s' w' hs') ∧
    (∀ out, o = .halt out →
      ∃ m s' w' e',
        Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s2 w m s' w' ∧
        StepExits P (specHost regionLen creations) I m s' w' e' ∧
        OutMatches out e') := by
  have hlen256 : len < 2 ^ 256 := by omega
  have hlen31Lt : len + 31 < 2 ^ 256 := by omega
  -- U: bOldJoin[0]: vNewLen = MemSlice::len(vSliceObj)
  rw [hbOjB] at hbmOj
  obtain ⟨oLen, hcLen, hbmOj1⟩ := hbody_call_out_ds (vs := [.ptr objBlk 0]) hbmOj (by
    simp only [List.mapM_cons, List.mapM_nil, evalOp, hEvObj, pure_bind]; rfl)
  obtain ⟨hoLen, hLenRet0⟩ := memSliceField_sound (regionLen := regionLen) (creations := creations) (I := I)
    (idx := 1) (objBlk := objBlk) (cSl := cSl) (xs := #[.ptr (e.addr + baseOff), .int len])
    (val := .int len) (hv := .int 256 len) (w := w) (rest := [])
    hlenOk (.inr rfl) hobj2 hwrObj1 hldObj1
      (by simp only [Fe.Sonatina.H.Val.fits, beq_self_eq_true, Bool.true_and]; exact decide_eq_true hlen256)
      hcSl rfl hcLen
  subst hoLen
  obtain ⟨envOj1, hbvOj1, hbmOj2⟩ := hbmOj1
  have henvOj1 := bindVals_one_eq hbvOj1; subst henvOj1
  -- N: nb3[0..8]
  have hSt3 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid3_0, .define vOldW (.forward fOld3)⟩, ⟨sid3_1, .define vMS3 (.makeView plSp3 .read)⟩,
        ⟨sid3_2, .define vLenU3 (.call csL3 lenN aL3 eL3)⟩, ⟨sid3_3, .define vLen256_3 (.scalarCast sc3 toTy3)⟩,
        ⟨sid3_4, .define vNewLenN (.forward fL256_3)⟩, ⟨sid3_5, .define vZ0_3 (.const c0_3)⟩,
        ⟨sid3_6, .define vZ1_3 (.forward fZ0_3)⟩, ⟨sid3_7, .store plR0_3 svZ3⟩,
        ⟨sid3_8, .define v32_3 (.const c32_3)⟩, ⟨sid3_9, .define vLt3 (.binary (.comp .lt) l3_1 r3_1)⟩][k]? = some st_k) →
      nb3.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss3]; exact hk
  have hSt3End : nb3.statements[10]? = none := by rw [← Array.getElem?_toList, hss3]; rfl
  have hplSp3Eq : plSp3 = ⟨.capabilityTarget vSpF, #[], plSp3.ty⟩ := by cases plSp3; simp at hplSp3; simp [hplSp3.1, hplSp3.2]
  have hplR03Eq : plR0_3 = ⟨.root 0, #[], plR0_3.ty⟩ := by cases plR0_3; simp at hplR03; simp [hplR03.1, hplR03.2]
  have hN3_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3) (rest := rest) (s := s2) (w := w)
    ⟨h3B ▸ hnf, by rw [h3B, h3Blk]; exact hnb3, by rw [h3St]; exact hSt3 0 _ rfl, h3W⟩
    (by rw [hfOld3V]; exact h3_pOW) (by rw [h3Sz]; exact hvOldWLt)
  let fr3_1 := (fr3.setVal vOldW (.int oldWords)).succ
  obtain ⟨viSp, tiSp, ckSp, stySp, hviSp, htiSp, htkSp⟩ := hasCapTargetDS_spec hcapSpF
  have hN3_1 : Steps P (specHost regionLen creations) I ⟨fr3_1 :: rest⟩ s2 w
      ⟨(fr3_1.setVal vMS3 (.ref (.cell cSl []))).succ :: rest⟩ s2 w :=
    steps_makeView_capTarget
      ⟨h3B ▸ hnf, by show fr3.body.blocks[fr3.block]? = _; rw [h3B, h3Blk]; exact hnb3,
       by show nb3.statements[fr3.stmt + 1]? = _; rw [h3St, ← hplSp3Eq]; exact hSt3 1 _ rfl, rfl⟩
      (by show fr3.body.values[vSpF]? = _; rw [h3B]; exact hviSp) htiSp htkSp
      (by rw [succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 4) rfl rfl (by decide))]; exact h3_spF)
      (by rw [succ_setVal_env_size, h3Sz]; exact hvMS3Lt)
  let fr3_2 := (fr3_1.setVal vMS3 (.ref (.cell cSl []))).succ
  obtain ⟨heL3, hmaL3⟩ := mapM_args_1_ds (fr := fr3_2) haL3
    (succ_setVal_env_self (fr := fr3_1) (by rw [succ_setVal_env_size, h3Sz]; exact hvMS3Lt))
  subst heL3
  have hlenBody : (bodyOf P lenN).isSome = true := by
    unfold memSliceFieldOk Fe.Link2.sliceFieldLoadOk Fe.Link2.sliceFieldLoadNOk at hlenOk
    simp only [Bool.and_eq_true] at hlenOk
    cases h : nBodyOf P lenN with
    | none => simp [h] at hlenOk
    | some _ => simp [bodyOf, h]
  have hLenRet := (memSliceField_sound (regionLen := regionLen) (creations := creations) (I := I)
    (idx := 1) (objBlk := objBlk) (cSl := cSl) (xs := #[.ptr (e.addr + baseOff), .int len])
    (val := .int len) (hv := .int 256 len) (w := w)
    (rest := { fr3_2 with work := [], pending := some ⟨.define vLenU3, #[]⟩ } :: rest)
    hlenOk (.inr rfl) hobj2 hwrObj1 hldObj1
      (by simp only [Fe.Sonatina.H.Val.fits, beq_self_eq_true, Bool.true_and]; exact decide_eq_true hlen256)
      hcSl rfl hcLen).2
  have hN3_2 : Steps P (specHost regionLen creations) I ⟨fr3_2 :: rest⟩ s2 w
      ⟨(fr3_2.setVal vLenU3 (.int len)).succ :: rest⟩ s2 w :=
    steps_call_body_define
      ⟨h3B ▸ hnf, by show fr3.body.blocks[fr3.block]? = _; rw [h3B, h3Blk]; exact hnb3,
       by show nb3.statements[fr3.stmt + 1 + 1]? = _; rw [h3St]; exact hSt3 2 _ rfl, rfl⟩
      hmaL3 hlenBody (by rw [succ_setVal_env_size, succ_setVal_env_size, h3Sz]; exact hvLenU3Lt) h3Pend hLenRet
  let fr3_3 := (fr3_2.setVal vLenU3 (.int len)).succ
  have hN3_3 : StepTo P (specHost regionLen creations) I ⟨fr3_3 :: rest⟩ s2 w
      ⟨(fr3_3.setVal vLen256_3 (.int len)).succ :: rest⟩ s2 w :=
    step_define_scalarCast_u256
      ⟨h3B ▸ hnf, by show fr3.body.blocks[fr3.block]? = _; rw [h3B, h3Blk]; exact hnb3,
       by show nb3.statements[fr3.stmt + 1 + 1 + 1]? = _; rw [h3St]; exact hSt3 3 _ rfl, rfl⟩
      (by show isAnyIntVal P fr3.body sc3.value = true; rw [h3B, hsc3V]
          obtain ⟨vi, ti, hvi, hti, htk⟩ := isU256Val_ty_ds htuLenU3
          simp [isAnyIntVal, hvi, hti, htk])
      htoTy3
      (by rw [hsc3V]; exact succ_setVal_env_self (fr := fr3_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h3Sz]; exact hvLenU3Lt))
      hlen256
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h3Sz]; exact hvLen256Lt)
  let fr3_4 := (fr3_3.setVal vLen256_3 (.int len)).succ
  have hN3_4 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3_4) (rest := rest) (s := s2) (w := w)
    ⟨h3B ▸ hnf, by show fr3.body.blocks[fr3.block]? = _; rw [h3B, h3Blk]; exact hnb3,
     by show nb3.statements[fr3.stmt + 1 + 1 + 1 + 1]? = _; rw [h3St]; exact hSt3 4 _ rfl, rfl⟩
    (by rw [hfL256V]; exact succ_setVal_env_self (fr := fr3_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h3Sz]; exact hvLen256Lt))
    (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h3Sz]; exact hvNewLenLt)
  let fr3_5_raw := (fr3_4.setVal vNewLenN (.int len)).succ
  obtain ⟨fr3_5, hfr3_5Eq, h35F, h35B, h35Blk, h35St, h35W, h35Pend, h35Rts, h35Sz, h35Env, h35Sess, h35Bor, _⟩ :=
    frame_seal_ds (fr := fr3_5_raw) (f := gN) (b := b) (blk := 3) (st := 5) (rs := fr3_5_raw.roots) (n := b.values.size)
      h3F h3B h3Blk (by show fr3.stmt + 1 + 1 + 1 + 1 + 1 = 5; rw [h3St])
      rfl h3Pend rfl (by simp only [fr3_5_raw, fr3_4, fr3_3, fr3_2, fr3_1, succ_setVal_env_size, h3Sz])
  have h35_r0 : fr3_5.roots[0]? = some (some (.cell cR0 [])) := by
    rw [h35Rts]; exact succ_setVal_rootK_ds (h3B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h3B ▸ hroots0) hrt0Slot
      (succ_setVal_rootK_ds (h3B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h3B ▸ hroots0) hrt0Slot
        (succ_setVal_rootK_ds (h3B ▸ hroots0) hrt0Slot h3R0))))
  have h35_r1 : fr3_5.roots[1]? = some (some (.cell cR1 [])) := by
    rw [h35Rts]; exact succ_setVal_rootK_ds (h3B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h3B ▸ hroots1) hrt1Slot
      (succ_setVal_rootK_ds (h3B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h3B ▸ hroots1) hrt1Slot
        (succ_setVal_rootK_ds (h3B ▸ hroots1) hrt1Slot h3R1))))
  have h35_r2 : fr3_5.roots[2]? = some (some (.cell cR2 [])) := by
    rw [h35Rts]; exact succ_setVal_rootK_ds (h3B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h3B ▸ hroots2) hrt2Slot
      (succ_setVal_rootK_ds (h3B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h3B ▸ hroots2) hrt2Slot
        (succ_setVal_rootK_ds (h3B ▸ hroots2) hrt2Slot h3R2))))
  have h35_0 : fr3_5.env[0]? = some (some (.ref (.host .storage slot none))) := by
    rw [h35Env, succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 8) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 7) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 6) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 5) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 4) rfl rfl (by decide))]; exact h3_0
  have h35_spF : fr3_5.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
    rw [h35Env, succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 8) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 7) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 6) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 5) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 4) rfl rfl (by decide))]; exact h3_spF
  have h35_ow : fr3_5.env[vOldW]? = some (some (.int oldWords)) := by
    rw [h35Env, succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 4) (j := 8) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 4) (j := 7) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 4) (j := 6) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 4) (j := 5) rfl rfl (by decide))]
    exact succ_setVal_env_self (fr := fr3) (by rw [h3Sz]; exact hvOldWLt)
  have h35_nl : fr3_5.env[vNewLenN]? = some (some (.int len)) := by
    rw [h35Env]; exact succ_setVal_env_self (fr := fr3_4)
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h3Sz]; exact hvNewLenLt)
  -- nb3[5..9]
  have hN3_5 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3_5) (rest := rest) (s := s2) (w := w)
    ⟨h35B ▸ hnf, by rw [h35B, h35Blk]; exact hnb3, by rw [h35St]; exact hSt3 5 _ rfl, h35W⟩
    hc03 (by decide) (by rw [h35Sz]; exact hvZ03Lt)
  let fr3_6 := (fr3_5.setVal vZ0_3 (.int 0)).succ
  have hN3_6 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3_6) (rest := rest) (s := s2) (w := w)
    ⟨h35B ▸ hnf, by show fr3_5.body.blocks[fr3_5.block]? = _; rw [h35B, h35Blk]; exact hnb3,
     by show nb3.statements[fr3_5.stmt + 1]? = _; rw [h35St]; exact hSt3 6 _ rfl, rfl⟩
    (by rw [hfZ03V]; exact succ_setVal_env_self (fr := fr3_5) (by rw [h35Sz]; exact hvZ03Lt))
    (by rw [succ_setVal_env_size, h35Sz]; exact hvZ13Lt)
  let fr3_7 := (fr3_6.setVal vZ1_3 (.int 0)).succ
  let s3 : InterpState := { s2 with cells := s2.cells.set! cR0 (some (.int 0)) }
  have hN3_7 : Steps P (specHost regionLen creations) I ⟨fr3_7 :: rest⟩ s2 w ⟨fr3_7.succ :: rest⟩ s3 w :=
    steps_store_rootK_ds
      ⟨h35B ▸ hnf, by show fr3_5.body.blocks[fr3_5.block]? = _; rw [h35B, h35Blk]; exact hnb3,
       by show nb3.statements[fr3_5.stmt + 1 + 1]? = _; rw [h35St, ← hplR03Eq]; exact hSt3 7 _ rfl, rfl⟩
      (h35B ▸ hroots0) (succ_setVal_rootK_ds (h35B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h35B ▸ hroots0) hrt0Slot h35_r0))
      (by rw [hsvZ3V]; exact succ_setVal_env_self (fr := fr3_6) (by rw [succ_setVal_env_size, h35Sz]; exact hvZ13Lt))
      hcR0Lt
  let fr3_8 := fr3_7.succ
  have hN3_8 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3_8) (rest := rest) (s := s3) (w := w)
    ⟨h35B ▸ hnf, by show fr3_5.body.blocks[fr3_5.block]? = _; rw [h35B, h35Blk]; exact hnb3,
     by show nb3.statements[fr3_5.stmt + 1 + 1 + 1]? = _; rw [h35St]; exact hSt3 8 _ rfl, rfl⟩
    hc323 (by decide) (by rw [show fr3_8.env.size = fr3_7.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, h35Sz]; exact hv323Lt)
  let fr3_9 := (fr3_8.setVal v32_3 (.int 32)).succ
  have hN3_9 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr3_9) (rest := rest) (s := s3) (w := w)
    ⟨h35B ▸ hnf, by show fr3_5.body.blocks[fr3_5.block]? = _; rw [h35B, h35Blk]; exact hnb3,
     by show nb3.statements[fr3_5.stmt + 1 + 1 + 1 + 1]? = _; rw [h35St]; exact hSt3 9 _ rfl, rfl⟩
    (by rw [hl31V, succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 8) (j := 11) rfl rfl (by decide)),
        show fr3_8.env = fr3_7.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 8) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 8) (j := 9) rfl rfl (by decide))]; exact h35_nl)
    (by rw [hr31V]; exact succ_setVal_env_self (fr := fr3_8) (by rw [show fr3_8.env.size = fr3_7.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, h35Sz]; exact hv323Lt))
    (by show isU256Val P fr3_5.body l3_1.value = true; rw [h35B, hl31V]; exact htuNewLen)
    (by rw [succ_setVal_env_size, show fr3_8.env.size = fr3_7.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, h35Sz]; exact hvLt3Lt)
  have hrelS3 : StRel G s3 w st2 := stRel_setCell_fresh_ds hrel hn0CR0 hobjN0
  have hckS3 : CellsKeep n0 s0 s3 G G := cellsKeep_setCell_fresh_ds hck hn0CR0 hcR0Lt hobjN0
  have hcR0Lt3 : cR0 < s3.cells.size := by simpa [s3, Array.size_set!] using hcR0Lt
  have hcR1Lt3 : cR1 < s3.cells.size := by simpa [s3, Array.size_set!] using hcR1Lt
  have hcR2Lt3 : cR2 < s3.cells.size := by simpa [s3, Array.size_set!] using hcR2Lt
  have hcSlLt3 : cSl < s3.cells.size := by simpa [s3, Array.size_set!] using hcSlLt
  have hcR0_3 : s3.cells[cR0]? = some (some (.int 0)) := by simp [s3, Array.set!, hcR0Lt]
  have hcSl3 : s3.cells[cSl]? = some (some (.agg #[.ptr (e.addr + baseOff), .int len])) := by
    simp [s3, Array.set!, hcSlNe0.symm, hcSl]
  have hPre39 : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s2 w ⟨fr3_9 :: rest⟩ s3 w := by
    have hA : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s2 w ⟨fr3_5 :: rest⟩ s2 w := by
      rw [← hfr3_5Eq]; exact .step hN3_0 (hN3_1.trans (hN3_2.trans (.step hN3_3 (.single hN3_4))))
    exact hA.trans (.step hN3_5 (.step hN3_6 (hN3_7.trans (.single hN3_8))))
  -- Split on len < 32 (SHORT vs LONG)!
  by_cases hshort : len < 32
  · -- SHORT BRANCH: len < 32
    obtain ⟨envOj2, hbvOj2, hbmOj3⟩ := hbody_step_ok_ds (vals := [.int 1 1]) (st1 := st2) hbmOj2 (by
      simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, hshort])
    have henvOj2 := bindVals_one_eq hbvOj2; subst henvOj2
    have hboOj := hbody_nil_eq hbmOj3; subst hboOj; dsimp only at hresOj
    have hblksNS := hblocks_br_next_ds (cond := true) hbOjT
      (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, ↓reduceIte]) hresOj
    simp only [↓reduceIte] at hblksNS
    let envNS0 : HEnv := (envOj.insert vNewLen (.int 256 len)).insert vLt32 (.int 1 1)
    have hNS0_slot : envNS0[vSlot]? = some (.int 256 slot) := by
      simp only [envNS0, env_get_ne (nodup_ne_ds hndOjU (i := 4) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndOjU (i := 3) (j := 0) rfl rfl (by decide))]; exact hEvSlot
    have hNS0_obj : envNS0[vSliceObj]? = some (.ptr objBlk 0) := by
      simp only [envNS0, env_get_ne (nodup_ne_ds hndOjU (i := 4) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndOjU (i := 3) (j := 1) rfl rfl (by decide))]; exact hEvObj
    have hNS0_ow : envNS0[vOldWords]? = some (.int 256 oldWords) := by
      simp only [envNS0, env_get_ne (nodup_ne_ds hndOjU (i := 4) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndOjU (i := 3) (j := 2) rfl rfl (by decide))]; exact hEvOW
    have hNS0_nl : envNS0[vNewLen]? = some (.int 256 len) := by
      simp only [envNS0, env_get_ne (nodup_ne_ds hndOjU (i := 4) (j := 3) rfl rfl (by decide)),
        Std.TreeMap.getElem?_insert_self]
    have hcmpT : Fe.Sem.IntTy.compare .lt (len : Int) ((32 : Nat) : Int) = true := by
      simp [Fe.Sem.IntTy.compare]; omega
    rw [hcmpT] at hN3_9
    let fr3_10 := (fr3_9.setVal vLt3 (.bool true)).succ
    have hBr4 : StepTo P (specHost regionLen creations) I ⟨fr3_10 :: rest⟩ s3 w
        ⟨{ fr3_10 with block := 4, stmt := 0, work := [] } :: rest⟩ s3 w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr3_10) (blk := nb3) (tgtBlk := nb4) (cnd := cnd3) (tT := t4_3) (tF := t5_3) (cond := true)
        (rest := rest) (s := s3) (w := w)
        (h35B ▸ hnf) (by show fr3_5.body.blocks[fr3_5.block]? = _; rw [h35B, h35Blk]; exact hnb3)
        (by show nb3.statements[fr3_5.stmt + 1 + 1 + 1 + 1 + 1]? = none; rw [h35St]; exact hSt3End) rfl htm3
        (by rw [hcnd3V]; exact succ_setVal_env_self (fr := fr3_9) (by rw [succ_setVal_env_size, show fr3_8.env.size = fr3_7.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, h35Sz]; exact hvLt3Lt))
        (by show fr3_5.body.blocks[t4_3.block]? = some nb4; rw [h35B, ht43B]; exact hnb4) hp4 ht43A
      simpa [ht43B] using h
    let fr4_0_raw : Frame := { fr3_10 with block := 4, stmt := 0, work := [] }
    obtain ⟨fr4_0, hfr4_0Eq, h40F, h40B, h40Blk, h40St, h40W, h40Pend, h40Rts, h40Sz, h40Env, h40Sess, h40Bor, _⟩ :=
      frame_seal_ds (fr := fr4_0_raw) (f := gN) (b := b) (blk := 4) (st := 0) (rs := fr4_0_raw.roots) (n := b.values.size)
        h35F h35B rfl rfl rfl h35Pend rfl
        (by simp only [fr4_0_raw, fr3_10, fr3_9, fr3_8, fr3_7, fr3_6, succ_setVal_env_size, show fr3_8.env.size = fr3_7.env.size from rfl, h35Sz])
    have h40SessEq : fr4_0.sessions = #[(vSp, suspSpan, #[])] := by rw [h40Sess]; change fr3_5.sessions = _; rw [h35Sess]; exact h3Sess
    have h40BorEq : fr4_0.borrows = #[] := by rw [h40Bor]; change fr3_5.borrows = _; rw [h35Bor]; exact h3Bor
    have h40_r0 : fr4_0.roots[0]? = some (some (.cell cR0 [])) := by
      rw [h40Rts]; show fr3_10.roots[0]? = _
      have h1 : fr3_7.roots[0]? = some (some (.cell cR0 [])) :=
        succ_setVal_rootK_ds (h35B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h35B ▸ hroots0) hrt0Slot h35_r0)
      have h2 : fr3_8.roots[0]? = some (some (.cell cR0 [])) := h1
      exact succ_setVal_rootK_ds (h35B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h35B ▸ hroots0) hrt0Slot h2)
    have h40_r2 : fr4_0.roots[2]? = some (some (.cell cR2 [])) := by
      rw [h40Rts]; show fr3_10.roots[2]? = _
      have h1 : fr3_7.roots[2]? = some (some (.cell cR2 [])) :=
        succ_setVal_rootK_ds (h35B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h35B ▸ hroots2) hrt2Slot h35_r2)
      have h2 : fr3_8.roots[2]? = some (some (.cell cR2 [])) := h1
      exact succ_setVal_rootK_ds (h35B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h35B ▸ hroots2) hrt2Slot h2)
    have h40_0 : fr4_0.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h40Env, succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 11) rfl rfl (by decide)),
        show fr3_8.env = fr3_7.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 9) rfl rfl (by decide))]; exact h35_0
    have h40_spF : fr4_0.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
      rw [h40Env, succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 11) rfl rfl (by decide)),
        show fr3_8.env = fr3_7.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 9) rfl rfl (by decide))]; exact h35_spF
    have h40_ow : fr4_0.env[vOldW]? = some (some (.int oldWords)) := by
      rw [h40Env, succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 4) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 4) (j := 11) rfl rfl (by decide)),
        show fr3_8.env = fr3_7.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 4) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 4) (j := 9) rfl rfl (by decide))]; exact h35_ow
    have h40_nl : fr4_0.env[vNewLenN]? = some (some (.int len)) := by
      rw [h40Env, succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 8) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 8) (j := 11) rfl rfl (by decide)),
        show fr3_8.env = fr3_7.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 8) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 8) (j := 9) rfl rfl (by decide))]; exact h35_nl
    have hTo4 : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s2 w ⟨fr4_0 :: rest⟩ s3 w := by
      rw [← hfr4_0Eq]; exact hPre39.trans (.step hN3_9 (.single hBr4))
    obtain ⟨hRetS, hHaltS⟩ := dynStringStore_shortBranch (vNewWords := vNewWords)
      info hslot hOW hshort he hfit hwrE hbaseOff hroots0 hrt0Slot hroots2 hrt2Slot
      hent hspE hcod hpinE hn0CR2 hobjN0 hcapSpF hnf
      hbNS hbNSP hbNSB hbNST hndNsU hskipShort hbSS hbSSP hbSSB hbSST hndSsU
      hbTJ hbTJP hbTJB hbTJT hprevSLNe hndTJ hbCL hbCLP hbCLB hbCLT hbidClNe hndClU
      hbCB hbCBP hbCBB hbCBT hndCbU hbCD hbCDP hbCDB hbCDT
      hnb4 hnb6 hnb10 hnb11 hnb12 hp6 hp10 hp11 hp12 htuNewLen
      hss4 htm4 hv04Lt hvMS4Lt hvPw4Lt hv24Lt hvMul4Lt hvOr4Lt hvU04Lt hvU14Lt hnd4N htuPw4
      hc04 hplSp4 haP4 hc24 hl41V hr41V hl42V hr42V hplS04B hplS04P hplS04Ty hsvOr4V hcu04 hfu04V ht64B ht64A
      hss6 htm6 hvSc6Lt hvScF6Lt hnd6N hplR0_6 hfSc6V hplR2_6 hsvSc6V ht10_6B ht10_6A
      hss10 htm10 hvI10Lt hvIF10Lt hvLt10Lt hnd10N htuIF10 hplR2_10 hfI10V hl10V hr10V hcnd10V ht11B ht11A ht12B ht12A
      hss11 htm11 hv011Lt hvKey11Lt hvU011Lt hv111Lt hvI111Lt hvNxt11Lt hvNxtF11Lt hvU111Lt hnd11N htuI111
      hc0_11 hplR2a_11 hplEnt11B hplEnt11P hplEnt11Ty hsv0_11V hcu0_11 hc1_11 hplR2b_11 hl11V hr11V hfNxt11V
      hplR2c_11 hsvNxt11V hcu1_11 ht10_11B ht10_11A hss12 htm12 hvU012Lt hcu0_12
      hpwOk hlocOk hslide
      hrelS3 hckS3 hobj2 hwrObj0 hwrObj1 hldObj0 hldObj1 hcR0_3 hcR2Lt3 hcSl3
      hNS0_slot hNS0_obj hNS0_ow hNS0_nl hblksNS
      h40F h40B h40Blk h40St h40W h40Pend h40Sz h40SessEq h40BorEq h40_r0 h40_r2 h40_0 h40_spF h40_ow h40_nl
    refine ⟨fun vals hs' ho => ?_, fun out ho => ?_⟩
    · obtain ⟨s', w', frRet, hck', hst', hret', hvals', hrel'⟩ := hRetS vals hs' ho
      exact ⟨s', w', frRet, hck', hTo4.trans hst', hret', hvals', hrel'⟩
    · obtain ⟨m, s', w', e', hst', hex', hmatch'⟩ := hHaltS out ho
      exact ⟨m, s', w', e', hTo4.trans hst', hex', hmatch'⟩
  · -- LONG BRANCH: 32 ≤ len
    have hlen255 : len < 2 ^ 255 - 64 := by
      have h1 := hrel.heap.inMem e he
      have h2 := hrel.heap.size
      have h3 := hrel.sum
      have h4 := hrel.req
      simp only [Fe.Sonatina.H.heapBudget] at hbud
      omega
    have hmul2Lt : len * 2 < 2 ^ 256 := by omega
    have hhdrLt : len * 2 + 1 < 2 ^ 256 := by omega
    obtain ⟨envOj2, hbvOj2, hbmOj3⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st2) hbmOj2 (by
      simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, hshort])
    have henvOj2 := bindVals_one_eq hbvOj2; subst henvOj2
    have hboOj := hbody_nil_eq hbmOj3; subst hboOj; dsimp only at hresOj
    have hblksNL := hblocks_br_next_ds (cond := false) hbOjT
      (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hresOj
    simp only [Bool.false_eq_true, ↓reduceIte] at hblksNL
    let envNL0 : HEnv := (envOj.insert vNewLen (.int 256 len)).insert vLt32 (.int 1 0)
    have hNL0_slot : envNL0[vSlot]? = some (.int 256 slot) := by
      simp only [envNL0, env_get_ne (nodup_ne_ds hndOjU (i := 4) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndOjU (i := 3) (j := 0) rfl rfl (by decide))]; exact hEvSlot
    have hNL0_obj : envNL0[vSliceObj]? = some (.ptr objBlk 0) := by
      simp only [envNL0, env_get_ne (nodup_ne_ds hndOjU (i := 4) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndOjU (i := 3) (j := 1) rfl rfl (by decide))]; exact hEvObj
    have hNL0_ow : envNL0[vOldWords]? = some (.int 256 oldWords) := by
      simp only [envNL0, env_get_ne (nodup_ne_ds hndOjU (i := 4) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndOjU (i := 3) (j := 2) rfl rfl (by decide))]; exact hEvOW
    have hNL0_nl : envNL0[vNewLen]? = some (.int 256 len) := by
      simp only [envNL0, env_get_ne (nodup_ne_ds hndOjU (i := 4) (j := 3) rfl rfl (by decide)),
        Std.TreeMap.getElem?_insert_self]
    have hcmpF : Fe.Sem.IntTy.compare .lt (len : Int) ((32 : Nat) : Int) = false := by
      simp [Fe.Sem.IntTy.compare]; omega
    rw [hcmpF] at hN3_9
    let fr3_10 := (fr3_9.setVal vLt3 (.bool false)).succ
    have hBr5 : StepTo P (specHost regionLen creations) I ⟨fr3_10 :: rest⟩ s3 w
        ⟨{ fr3_10 with block := 5, stmt := 0, work := [] } :: rest⟩ s3 w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr3_10) (blk := nb3) (tgtBlk := nb5) (cnd := cnd3) (tT := t4_3) (tF := t5_3) (cond := false)
        (rest := rest) (s := s3) (w := w)
        (h35B ▸ hnf) (by show fr3_5.body.blocks[fr3_5.block]? = _; rw [h35B, h35Blk]; exact hnb3)
        (by show nb3.statements[fr3_5.stmt + 1 + 1 + 1 + 1 + 1]? = none; rw [h35St]; exact hSt3End) rfl htm3
        (by rw [hcnd3V]; exact succ_setVal_env_self (fr := fr3_9) (by rw [succ_setVal_env_size, show fr3_8.env.size = fr3_7.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size, h35Sz]; exact hvLt3Lt))
        (by show fr3_5.body.blocks[t5_3.block]? = some nb5; rw [h35B, ht53B]; exact hnb5) hp5 ht53A
      simpa [ht53B] using h
    let fr5_0_raw : Frame := { fr3_10 with block := 5, stmt := 0, work := [] }
    obtain ⟨fr5_0, hfr5_0Eq, h50F, h50B, h50Blk, h50St, h50W, h50Pend, h50Rts, h50Sz, h50Env, h50Sess, h50Bor, _⟩ :=
      frame_seal_ds (fr := fr5_0_raw) (f := gN) (b := b) (blk := 5) (st := 0) (rs := fr5_0_raw.roots) (n := b.values.size)
        h35F h35B rfl rfl rfl h35Pend rfl
        (by simp only [fr5_0_raw, fr3_10, fr3_9, fr3_8, fr3_7, fr3_6, succ_setVal_env_size, show fr3_8.env.size = fr3_7.env.size from rfl, h35Sz])
    have h50SessEq : fr5_0.sessions = #[(vSp, suspSpan, #[])] := by rw [h50Sess]; change fr3_5.sessions = _; rw [h35Sess]; exact h3Sess
    have h50BorEq : fr5_0.borrows = #[] := by rw [h50Bor]; change fr3_5.borrows = _; rw [h35Bor]; exact h3Bor
    have h50_r0 : fr5_0.roots[0]? = some (some (.cell cR0 [])) := by
      rw [h50Rts]; show fr3_10.roots[0]? = _
      have h1 : fr3_7.roots[0]? = some (some (.cell cR0 [])) :=
        succ_setVal_rootK_ds (h35B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h35B ▸ hroots0) hrt0Slot h35_r0)
      have h2 : fr3_8.roots[0]? = some (some (.cell cR0 [])) := h1
      exact succ_setVal_rootK_ds (h35B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h35B ▸ hroots0) hrt0Slot h2)
    have h50_r1 : fr5_0.roots[1]? = some (some (.cell cR1 [])) := by
      rw [h50Rts]; show fr3_10.roots[1]? = _
      have h1 : fr3_7.roots[1]? = some (some (.cell cR1 [])) :=
        succ_setVal_rootK_ds (h35B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h35B ▸ hroots1) hrt1Slot h35_r1)
      have h2 : fr3_8.roots[1]? = some (some (.cell cR1 [])) := h1
      exact succ_setVal_rootK_ds (h35B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h35B ▸ hroots1) hrt1Slot h2)
    have h50_r2 : fr5_0.roots[2]? = some (some (.cell cR2 [])) := by
      rw [h50Rts]; show fr3_10.roots[2]? = _
      have h1 : fr3_7.roots[2]? = some (some (.cell cR2 [])) :=
        succ_setVal_rootK_ds (h35B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h35B ▸ hroots2) hrt2Slot h35_r2)
      have h2 : fr3_8.roots[2]? = some (some (.cell cR2 [])) := h1
      exact succ_setVal_rootK_ds (h35B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h35B ▸ hroots2) hrt2Slot h2)
    have h50_0 : fr5_0.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h50Env, succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 11) rfl rfl (by decide)),
        show fr3_8.env = fr3_7.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 9) rfl rfl (by decide))]; exact h35_0
    have h50_spF : fr5_0.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
      rw [h50Env, succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 11) rfl rfl (by decide)),
        show fr3_8.env = fr3_7.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 9) rfl rfl (by decide))]; exact h35_spF
    have h50_ow : fr5_0.env[vOldW]? = some (some (.int oldWords)) := by
      rw [h50Env, succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 4) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 4) (j := 11) rfl rfl (by decide)),
        show fr3_8.env = fr3_7.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 4) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 4) (j := 9) rfl rfl (by decide))]; exact h35_ow
    have h50_nl : fr5_0.env[vNewLenN]? = some (some (.int len)) := by
      rw [h50Env, succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 8) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 8) (j := 11) rfl rfl (by decide)),
        show fr3_8.env = fr3_7.env from rfl,
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 8) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne_ds hnd3N (i := 8) (j := 9) rfl rfl (by decide))]; exact h35_nl
    have hTo5 : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s2 w ⟨fr5_0 :: rest⟩ s3 w := by
      rw [← hfr5_0Eq]; exact hPre39.trans (.step hN3_9 (.single hBr5))
    obtain ⟨hRetL, hHaltL⟩ := dynStringStore_longBranch
      info hslot hOW he hfit hwrE hbaseOff hlenEnc hlen31Lt hmul2Lt hhdrLt
      hroots0 hrt0Slot hroots1 hrt1Slot hroots2 hrt2Slot
      hent hspE hcod hpinE hn0CR0 hn0CR1 hn0CR2 hcR0Ne1 hcR2Ne1 hcSlNe0 hcSlNe1 hobjN0 hcapSpF hnf
      hbNL hbNLP hbNLB hbNLT hndNlU hbLL hbLLP hbLLB hbLLT hbidLlNe hndLlU
      hbLB hbLBP hbLBB hbLBT hndLbU hskipLong
      hbTJ hbTJP hbTJB hbTJT hprevSLNe hndTJ hbCL hbCLP hbCLB hbCLT hbidClNe hndClU
      hbCB hbCBP hbCBB hbCBT hndCbU hbCD hbCDP hbCDB hbCDT
      hnb5 hnb6 hnb7 hnb8 hnb9 hnb10 hnb11 hnb12 hp6 hp7 hp8 hp9 hp10 hp11 hp12 htuNewLen
      hss5 htm5 hv25Lt hvMul5Lt hv15Lt hvHdr5Lt hvU05Lt hvNw5Lt hvNwF5Lt hvU15Lt hv05Lt hv0F5Lt hnd5N htuMul5
      hc25 hl51V hr51V hc15 hl52V hr52V hplS05B hplS05P hplS05Ty hsvHdr5V hcu05 haW5 hfNw5V
      hplR05 hsvNw5V hcu15 hc05 hf05V hplR15 hsv05V ht75B ht75A
      hss6 htm6 hvSc6Lt hvScF6Lt hnd6N hplR0_6 hfSc6V hplR2_6 hsvSc6V ht10_6B ht10_6A
      hss7 htm7 hvI7Lt hvIF7Lt hvNw7Lt hvLt7Lt hnd7N htuIF7 hplR1_7 hfI7V hplR0_7 hl7V hr7V hcnd7V ht8B ht8A ht9B ht9A
      hss8 htm8 hvI08Lt hvIF08Lt hv328Lt hvOff8Lt hvMS8Lt hvPw8Lt hvKey8Lt hvU08Lt hv18Lt hvI18Lt hvNxt8Lt hvNxtF8Lt hvU18Lt
      hnd8N htuIF08 htuI18 hplR1a_8 hfI08V hc32_8 hl81V hr81V hplSp_8 haPw8 hplR1b_8 hplEnt8B hplEnt8P hplEnt8Ty
      hsvPw8V hcu0_8 hc1_8 hplR1c_8 hl82V hr82V hfNxt8V hplR1d_8 hsvNxt8V hcu1_8 ht78B ht78A
      hss9 htm9 hvU09Lt hvU19Lt hnd9N hcu0_9 hfu09V ht69B ht69A
      hss10 htm10 hvI10Lt hvIF10Lt hvLt10Lt hnd10N htuIF10 hplR2_10 hfI10V hl10V hr10V hcnd10V ht11B ht11A ht12B ht12A
      hss11 htm11 hv011Lt hvKey11Lt hvU011Lt hv111Lt hvI111Lt hvNxt11Lt hvNxtF11Lt hvU111Lt hnd11N htuI111
      hc0_11 hplR2a_11 hplEnt11B hplEnt11P hplEnt11Ty hsv0_11V hcu0_11 hc1_11 hplR2b_11 hl11V hr11V hfNxt11V
      hplR2c_11 hsvNxt11V hcu1_11 ht10_11B ht10_11A hss12 htm12 hvU012Lt hcu0_12
      hpwOk hwcOk hlocOk hslide
      hrelS3 hckS3 hobj2 hwrObj0 hwrObj1 hldObj0 hldObj1 hcR0Lt3 hcR1Lt3 hcR2Lt3 hcSlLt3 hcSl3
      hNL0_slot hNL0_obj hNL0_ow hNL0_nl hblksNL
      h50F h50B h50Blk h50St h50W h50Pend h50Sz h50SessEq h50BorEq h50_r0 h50_r1 h50_r2 h50_0 h50_spF h50_ow h50_nl
    refine ⟨fun vals hs' ho => ?_, fun out ho => ?_⟩
    · obtain ⟨s', w', frRet, hck', hst', hret', hvals', hrel'⟩ := hRetL vals hs' ho
      exact ⟨s', w', frRet, hck', hTo5.trans hst', hret', hvals', hrel'⟩
    · obtain ⟨m, s', w', e', hst', hex', hmatch'⟩ := hHaltL out ho
      exact ⟨m, s', w', e', hTo5.trans hst', hex', hmatch'⟩

private theorem match_params_store_ds {α : Type} {ps : List (Nat × Fe.Sonatina.Ty)}
    {f : Nat → Nat → Fe.Sonatina.Ty → Option α} {x : α}
    (h : (match ps with | [(v0, .int 256), (v1, ty1)] => f v0 v1 ty1 | _ => none) = some x) :
    ∃ v0 v1 ty1, ps = [(v0, .int 256), (v1, ty1)] ∧ f v0 v1 ty1 = some x := by
  rcases ps with _ | ⟨⟨v0, ty0⟩, _ | ⟨⟨v1, ty1⟩, _ | _⟩⟩
  · cases h
  · simp only at h; cases h
  · cases ty0 with
    | int w =>
      by_cases hw : w = 256
      · subst hw; exact ⟨v0, v1, ty1, rfl, h⟩
      · simp [hw] at h
    | _ => simp only at h; cases h
  · simp only at h; cases h

private def dsStoreTailCheck (P : Program) (U : HModule) (b : Body)
    (storedLenU wcU lenU pwU locU : String) : Option (String × FuncId) := do
  if !(b.inputs.size == 2 && b.roots.size == 3 && b.entries.size == 1 && 2 ≤ b.values.size) then none
  let entry0 ← b.entries[0]?
  if !(entry0.space == some .storage && entry0.codec.isNone &&
       isIntTy P entry0.keyTy 256 false && isIntTy P entry0.entryTy 256 false &&
       P.types[entry0.entryTy]?.map (·.pinned) == some none &&
       solStringStorageCapOk P b 0 entry0.collection) then none
  let inRootsOk := match b.inputs.toList, b.roots.toList, b.values[0]?, b.values[1]? with
    | [i0, i1], [rt0, rt1, rt2], some vi0, some vi1 =>
      (match i0.input with | .param 0 _ false => true | _ => false) && i0.target == .value 0 &&
      (match i1.input with | .param 1 _ false => true | _ => false) && i1.target == .value 1 &&
      P.types[vi0.ty]?.isSome && capTy P vi0.ty &&
      (match P.types[vi1.ty]? with
       | some ti1 =>
         match ti1.kind with
         | .capability _ innerTy => (P.types[innerTy]?.map (·.dynString)) == some true
         | _ => false
       | none => false) &&
      isRootSlot rt0 && isRootSlot rt1 && isRootSlot rt2 &&
      P.types[rt0.ty]?.isSome && P.types[rt1.ty]?.isSome && P.types[rt2.ty]?.isSome
    | _, _, _, _ => false
  if !inRootsOk then none
  let nb0 ← b.blocks[0]?
  let nb1 ← b.blocks[1]?
  let nb2 ← b.blocks[2]?
  let nb3 ← b.blocks[3]?
  let nb4 ← b.blocks[4]?
  let nb5 ← b.blocks[5]?
  let nb6 ← b.blocks[6]?
  let nb7 ← b.blocks[7]?
  let nb8 ← b.blocks[8]?
  let nb9 ← b.blocks[9]?
  let nb10 ← b.blocks[10]?
  let nb11 ← b.blocks[11]?
  let nb12 ← b.blocks[12]?
  if !(nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty && nb4.params.isEmpty &&
       nb5.params.isEmpty && nb6.params.isEmpty && nb7.params.isEmpty && nb8.params.isEmpty &&
       nb9.params.isEmpty && nb10.params.isEmpty && nb11.params.isEmpty && nb12.params.isEmpty) then none
  let (vSp, vSpF, vOlF, spanN, storedLenN) ← dsStoreNB0 P b nb0
  let nb1Ok := match nb1.statements.toList, nb1.terminator with
    | [⟨_, .define vZ0 (.const c0)⟩, ⟨_, .define vZ1 (.forward fZ0)⟩], .goto t =>
      vZ0 < b.values.size && vZ1 < b.values.size &&
      [0, vSp, vSpF, vZ0, vZ1].Nodup &&
      sconstInt? P c0 == some 0 && fZ0.value == vZ0 && t.block == 3 && argVals t.args == [vZ1]
    | _, _ => false
  let wcN ← dsStoreNB2 b nb2 vSp vSpF vOlF
  let (vOldW, vNewLen, lenN) ← dsStoreNB3 P b nb3 vSp vSpF
  let pwN ← dsStoreNB4 P b nb4 vSp vSpF vOldW vNewLen
  let nb5Ok := match nb5.statements.toList, nb5.terminator with
    | [⟨_, .define v2 (.const c2)⟩,
       ⟨_, .define vMul (.binary (.mul .wrapping) l1 r1)⟩,
       ⟨_, .define v1 (.const c1)⟩,
       ⟨_, .define vHdr (.binary (.add .wrapping) l2 r2)⟩,
       ⟨_, .store plS0 svHdr⟩,
       ⟨_, .define vU0 (.const cu0)⟩,
       ⟨_, .define vNw (.call _ wN2 aW2 eW2)⟩,
       ⟨_, .define vNwF (.forward fNw)⟩,
       ⟨_, .store plR0 svNw⟩,
       ⟨_, .define vU1 (.const cu1)⟩,
       ⟨_, .define v0 (.const c0)⟩,
       ⟨_, .define v0F (.forward f0)⟩,
       ⟨_, .store plR1 sv0⟩],
      .goto t =>
      v2 < b.values.size && vMul < b.values.size && v1 < b.values.size && vHdr < b.values.size &&
      vU0 < b.values.size && vNw < b.values.size && vNwF < b.values.size && vU1 < b.values.size &&
      v0 < b.values.size && v0F < b.values.size &&
      [0, vSp, vSpF, vOldW, vNewLen, v2, vMul, v1, vHdr, vU0, vNw, vNwF, vU1, v0, v0F].Nodup &&
      isU256Val P b v2 && isU256Val P b vMul && isU256Val P b v1 &&
      sconstInt? P c2 == some 2 && l1.value == vNewLen && r1.value == v2 &&
      sconstInt? P c1 == some 1 && l2.value == vMul && r2.value == v1 &&
      plS0.base == .capabilityTarget 0 && plS0.path.toList == [.field 0, .field 0] && isIntTy P plS0.ty 256 false && svHdr.value == vHdr &&
      sconstUnitIs cu0 && wN2 == wcN && callArgsIs aW2 eW2 [vNewLen] && fNw.value == vNw &&
      plR0.base == .root 0 && plR0.path.isEmpty && svNw.value == vNwF && sconstUnitIs cu1 &&
      sconstInt? P c0 == some 0 && f0.value == v0 &&
      plR1.base == .root 1 && plR1.path.isEmpty && sv0.value == v0F &&
      t.block == 7 && t.args.isEmpty
    | _, _ => false
  let nb6Ok := match nb6.statements.toList, nb6.terminator with
    | [⟨_, .define vSc (.load plR0 _)⟩,
       ⟨_, .define vScF (.forward fSc)⟩,
       ⟨_, .store plR2 svSc⟩],
      .goto t =>
      vSc < b.values.size && vScF < b.values.size &&
      [0, vOldW, vSc, vScF].Nodup &&
      plR0.base == .root 0 && plR0.path.isEmpty && fSc.value == vSc &&
      plR2.base == .root 2 && plR2.path.isEmpty && svSc.value == vScF &&
      t.block == 10 && t.args.isEmpty
    | _, _ => false
  let nb7Ok := match nb7.statements.toList, nb7.terminator with
    | [⟨_, .define vI (.load plR1 _)⟩,
       ⟨_, .define vIF (.forward fI)⟩,
       ⟨_, .define vNw (.load plR0 _)⟩,
       ⟨_, .define vLt (.binary (.comp .lt) l1 r1)⟩],
      .branch cnd t8 t9 =>
      vI < b.values.size && vIF < b.values.size && vNw < b.values.size && vLt < b.values.size &&
      [0, vSp, vSpF, vOldW, vI, vIF, vNw, vLt].Nodup &&
      isU256Val P b vIF && isU256Val P b vNw &&
      plR1.base == .root 1 && plR1.path.isEmpty && fI.value == vI &&
      plR0.base == .root 0 && plR0.path.isEmpty && l1.value == vIF && r1.value == vNw &&
      cnd.value == vLt && t8.block == 8 && t8.args.isEmpty && t9.block == 9 && t9.args.isEmpty
    | _, _ => false
  let nb8Ok := match nb8.statements.toList, nb8.terminator with
    | [⟨_, .define vI0 (.load plR1a _)⟩,
       ⟨_, .define vIF0 (.forward fI0)⟩,
       ⟨_, .define v32 (.const c32)⟩,
       ⟨_, .define vOff (.binary (.mul .wrapping) l1 r1)⟩,
       ⟨_, .define vMS (.makeView plSp .read)⟩,
       ⟨_, .define vPw (.call _ pN2 aP2 eP2)⟩,
       ⟨_, .define vKey (.load plR1b _)⟩,
       ⟨_, .store plEnt svPw⟩,
       ⟨_, .define vU0 (.const cu0)⟩,
       ⟨_, .define v1 (.const c1)⟩,
       ⟨_, .define vI1 (.load plR1c _)⟩,
       ⟨_, .define vNxt (.binary (.add .wrapping) l2 r2)⟩,
       ⟨_, .define vNxtF (.forward fNxt)⟩,
       ⟨_, .store plR1d svNxt⟩,
       ⟨_, .define vU1 (.const cu1)⟩],
      .goto t =>
      vI0 < b.values.size && vIF0 < b.values.size && v32 < b.values.size && vOff < b.values.size &&
      vMS < b.values.size && vPw < b.values.size && vKey < b.values.size && vU0 < b.values.size &&
      v1 < b.values.size && vI1 < b.values.size && vNxt < b.values.size && vNxtF < b.values.size &&
      vU1 < b.values.size &&
      [0, vSp, vSpF, vOldW, vI0, vIF0, v32, vOff, vMS, vPw, vKey, vU0, v1, vI1, vNxt, vNxtF, vU1].Nodup &&
      isU256Val P b vIF0 && isU256Val P b v32 && isU256Val P b vI1 && isU256Val P b v1 &&
      plR1a.base == .root 1 && plR1a.path.isEmpty && fI0.value == vI0 &&
      sconstInt? P c32 == some 32 && l1.value == vIF0 && r1.value == v32 &&
      plSp.base == .capabilityTarget vSpF && plSp.path.isEmpty &&
      pN2 == pwN && callArgsIs aP2 eP2 [vMS, vOff] &&
      plR1b.base == .root 1 && plR1b.path.isEmpty &&
      plEnt.base == .capabilityTarget 0 && plEnt.path.toList == [.field 0, .entry vKey] && isIntTy P plEnt.ty 256 false && svPw.value == vPw &&
      sconstUnitIs cu0 && sconstInt? P c1 == some 1 &&
      plR1c.base == .root 1 && plR1c.path.isEmpty && l2.value == vI1 && r2.value == v1 &&
      fNxt.value == vNxt && plR1d.base == .root 1 && plR1d.path.isEmpty && svNxt.value == vNxtF &&
      sconstUnitIs cu1 && t.block == 7 && t.args.isEmpty
    | _, _ => false
  let nb9Ok := match nb9.statements.toList, nb9.terminator with
    | [⟨_, .end acc⟩, ⟨_, .define vU0 (.const cu0)⟩, ⟨_, .define vU1 (.forward fu0)⟩], .goto t =>
      vU0 < b.values.size && vU1 < b.values.size &&
      [0, vOldW, vU0, vU1].Nodup && acc == vSp && sconstUnitIs cu0 && fu0.value == vU0 &&
      t.block == 6 && t.args.isEmpty
    | _, _ => false
  let nb10Ok := match nb10.statements.toList, nb10.terminator with
    | [⟨_, .define vI (.load plR2 _)⟩,
       ⟨_, .define vIF (.forward fI)⟩,
       ⟨_, .define vLt (.binary (.comp .lt) l1 r1)⟩],
      .branch cnd t11 t12 =>
      vI < b.values.size && vIF < b.values.size && vLt < b.values.size &&
      [0, vOldW, vI, vIF, vLt].Nodup && isU256Val P b vIF && isU256Val P b vOldW &&
      plR2.base == .root 2 && plR2.path.isEmpty && fI.value == vI &&
      l1.value == vIF && r1.value == vOldW && cnd.value == vLt &&
      t11.block == 11 && t11.args.isEmpty && t12.block == 12 && t12.args.isEmpty
    | _, _ => false
  let nb11Ok := match nb11.statements.toList, nb11.terminator with
    | [⟨_, .define v0 (.const c0)⟩,
       ⟨_, .define vKey (.load plR2a _)⟩,
       ⟨_, .store plEnt sv0⟩,
       ⟨_, .define vU0 (.const cu0)⟩,
       ⟨_, .define v1 (.const c1)⟩,
       ⟨_, .define vI1 (.load plR2b _)⟩,
       ⟨_, .define vNxt (.binary (.add .wrapping) l1 r1)⟩,
       ⟨_, .define vNxtF (.forward fNxt)⟩,
       ⟨_, .store plR2c svNxt⟩,
       ⟨_, .define vU1 (.const cu1)⟩],
      .goto t =>
      v0 < b.values.size && vKey < b.values.size && vU0 < b.values.size && v1 < b.values.size &&
      vI1 < b.values.size && vNxt < b.values.size && vNxtF < b.values.size && vU1 < b.values.size &&
      [0, vOldW, v0, vKey, vU0, v1, vI1, vNxt, vNxtF, vU1].Nodup &&
      isU256Val P b vI1 && isU256Val P b v1 &&
      sconstInt? P c0 == some 0 && plR2a.base == .root 2 && plR2a.path.isEmpty &&
      plEnt.base == .capabilityTarget 0 && plEnt.path.toList == [.field 0, .entry vKey] && isIntTy P plEnt.ty 256 false && sv0.value == v0 &&
      sconstUnitIs cu0 && sconstInt? P c1 == some 1 &&
      plR2b.base == .root 2 && plR2b.path.isEmpty && l1.value == vI1 && r1.value == v1 &&
      fNxt.value == vNxt && plR2c.base == .root 2 && plR2c.path.isEmpty && svNxt.value == vNxtF &&
      sconstUnitIs cu1 && t.block == 10 && t.args.isEmpty
    | _, _ => false
  let nb12Ok := match nb12.statements.toList, nb12.terminator with
    | [⟨_, .define vU0 (.const cu0)⟩], .return none =>
      vU0 < b.values.size && sconstUnitIs cu0
    | _, _ => false
  let locN := entry0.locate
  if !(nb1Ok && nb5Ok && nb6Ok && nb7Ok && nb8Ok && nb9Ok && nb10Ok && nb11Ok && nb12Ok &&
       dynStringSpanRefNOk P spanN && wordCountOk P U wcU wcN &&
       memSliceFieldOk P U 1 lenU lenN && payloadWordOk P U pwU pwN &&
       payloadLocateOk P U locU locN) then none
  storedLenOk P U storedLenU storedLenN

private theorem dynStringStore_n_run {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU revU : String} {gN revN : FuncId}
    {f : HFunc} {b : Body} {vSlot vStr : Nat} {strTy sliceTy slTy locTypL locTypC : Fe.Sonatina.Ty}
    {b0 b1 bSpan bSpanStore bAfterSpan bLoadOld bOldShort bOldLong bOldJoin
     bNewShort bShortStore bNewLong bLongLoop bLongBody bTailJoin
     bClearLoop bClearBody bClearDone : HBlock}
    {vSliceObj bid1 bidSpan vPtrSp vDataPtr vStrLen bidSpanStore vSlAgg bidAfterSpan bidLoadOld
     vOld0 vOldLen vBitLo vEq0Lo bidOldShort bidOldLong bidOldJoin vOldWc
     vOldWords vNewLen vLt32 bidNewShort bidNewLong vShortPw bidShortMid prevShort bidShortStore
     vMul2S vWordS bidAfterShort vMul2L vHdrL vNewWords bidLongLoop
     vIdxL vNextLPhi vCL bidLongBody bidLongExit vOffL vPwL vLocL vSlotIL
     prevLongExit vStartClear bidClearLoop vIdxC vNextCPhi vC bidClearBody bidClearDone
     vLocC vSlotIC : Nat}
    {storedLenU wcU lenU pwU locU : String}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {slot : Nat} {arg1 : Value}
    {e : HeapEntry} {off len encSize : Nat}
    {effects : Array (Nat × Ref)} {rest : List Frame}
    (huf : S.module.func? gU = some f) (hbn : bodyOf P gN = some b)
    (hfParams : f.params = [(vSlot, .int 256), (vStr, strTy)])
    (hbEnt : b.entry = 0) (hbPC : b.paramCount = 2) (hbNoFl : simpleNoFlags b = true)
    (hb0Head : f.blocks.head? = some b0) (hb0P : b0.phis = [])
    (hb0B : b0.body = [⟨[(vSliceObj, .objRef sliceTy)], .objAlloc sliceTy⟩])
    (hb0T : b0.term = .base (.jump bid1))
    (hslicePair : isPairI256Struct S.module sliceTy = true)
    (hnd0U : [vSlot, vStr, vSliceObj].Nodup)
    (hb1 : f.block? bid1 = some b1) (hb1P : b1.phis = []) (hb1B : b1.body = []) (hb1T : b1.term = .base (.jump bidSpan))
    (hbSpan : f.block? bidSpan = some bSpan) (hbSpanP : bSpan.phis = [])
    (hbSpanB : bSpan.body =
      [⟨[(vPtrSp, .int 256)], .extractConst (.var vStr) 0⟩,
       ⟨[(vDataPtr, .int 256)], .base (.bin .add (.var vPtrSp) (.imm 256 32))⟩,
       ⟨[(vStrLen, .int 256)], .extractConst (.var vStr) 1⟩])
    (hbSpanT : bSpan.term = .base (.jump bidSpanStore))
    (hndSpanU : [vSlot, vStr, vSliceObj, vPtrSp, vDataPtr, vStrLen].Nodup)
    (hbSpanStore : f.block? bidSpanStore = some bSpanStore) (hbSpanStoreP : bSpanStore.phis = [])
    (hbSpanStoreB : bSpanStore.body =
      [⟨[(vSlAgg, slTy)], .aggMake slTy [.op (.var vDataPtr), .op (.var vStrLen)]⟩,
       ⟨[], .objStore slTy (.var vSliceObj) (.var vSlAgg)⟩])
    (hbSpanStoreT : bSpanStore.term = .base (.jump bidAfterSpan))
    (hslPair : isPairI256Struct S.module slTy = true)
    (hndStU : [vSlot, vSliceObj, vDataPtr, vStrLen, vSlAgg].Nodup)
    (hbAfterSpan : f.block? bidAfterSpan = some bAfterSpan) (hbAfterSpanP : bAfterSpan.phis = [])
    (hbAfterSpanB : bAfterSpan.body = []) (hbAfterSpanT : bAfterSpan.term = .base (.jump bidLoadOld))
    (hbLoadOld : f.block? bidLoadOld = some bLoadOld) (hbLoadOldP : bLoadOld.phis = [])
    (hbLoadOldB : bLoadOld.body =
      [⟨[(vOld0, .int 256)], .base (.evm .sload [.var vSlot])⟩,
       ⟨[(vOldLen, .int 256)], .base (.call storedLenU [.var vOld0])⟩,
       ⟨[(vBitLo, .int 256)], .base (.bin .and (.var vOld0) (.imm 256 1))⟩,
       ⟨[(vEq0Lo, .int 1)], .base (.cmp .eq (.var vBitLo) (.imm 256 0))⟩])
    (hbLoadOldT : bLoadOld.term = .base (.br (.var vEq0Lo) bidOldShort bidOldLong))
    (hbidOldSLNe : bidOldShort ≠ bidOldLong)
    (hndLoU : [vSlot, vSliceObj, vOld0, vOldLen, vBitLo, vEq0Lo].Nodup)
    (hbOldShort : f.block? bidOldShort = some bOldShort) (hbOldShortP : bOldShort.phis = [])
    (hbOldShortB : bOldShort.body = []) (hbOldShortT : bOldShort.term = .base (.jump bidOldJoin))
    (hbOldLong : f.block? bidOldLong = some bOldLong) (hbOldLongP : bOldLong.phis = [])
    (hbOldLongB : bOldLong.body = [⟨[(vOldWc, .int 256)], .base (.call wcU [.var vOldLen])⟩])
    (hbOldLongT : bOldLong.term = .base (.jump bidOldJoin))
    (hndOlU : [vSlot, vSliceObj, vOldWc].Nodup)
    (hbOldJoin : f.block? bidOldJoin = some bOldJoin)
    (hbOldJoinP : bOldJoin.phis = [⟨vOldWords, .int 256, [(.imm 256 0, bidOldShort), (.var vOldWc, bidOldLong)]⟩])
    (hbOldJoinB : bOldJoin.body =
      [⟨[(vNewLen, .int 256)], .base (.call lenU [.var vSliceObj])⟩,
       ⟨[(vLt32, .int 1)], .base (.cmp .lt (.var vNewLen) (.imm 256 32))⟩])
    (hbOldJoinT : bOldJoin.term = .base (.br (.var vLt32) bidNewShort bidNewLong))
    (hndOjU : [vSlot, vSliceObj, vOldWords, vNewLen, vLt32].Nodup)
    (hbNewShort : f.block? bidNewShort = some bNewShort) (hbNewShortP : bNewShort.phis = [])
    (hbNewShortB : bNewShort.body = [⟨[(vShortPw, .int 256)], .base (.call pwU [.var vSliceObj, .imm 256 0])⟩])
    (hbNewShortT : bNewShort.term = .base (.jump bidShortMid))
    (hndNsU : [vSlot, vSliceObj, vOldWords, vNewLen, vShortPw].Nodup)
    (hskipShort : skipEmptyJumps f 8 bidNewShort bidShortMid = some (prevShort, bidShortStore))
    (hbShortStore : f.block? bidShortStore = some bShortStore) (hbShortStoreP : bShortStore.phis = [])
    (hbShortStoreB : bShortStore.body =
      [⟨[(vMul2S, .int 256)], .base (.bin .mul (.var vNewLen) (.imm 256 2))⟩,
       ⟨[(vWordS, .int 256)], .base (.bin .or (.var vShortPw) (.var vMul2S))⟩,
       ⟨[], .base (.evm .sstore [.var vSlot, .var vWordS])⟩])
    (hbShortStoreT : bShortStore.term = .base (.jump bidAfterShort))
    (hndSsU : [vSlot, vOldWords, vNewLen, vShortPw, vMul2S, vWordS].Nodup)
    (hbNewLong : f.block? bidNewLong = some bNewLong) (hbNewLongP : bNewLong.phis = [])
    (hbNewLongB : bNewLong.body =
      [⟨[(vMul2L, .int 256)], .base (.bin .mul (.var vNewLen) (.imm 256 2))⟩,
       ⟨[(vHdrL, .int 256)], .base (.bin .add (.var vMul2L) (.imm 256 1))⟩,
       ⟨[], .base (.evm .sstore [.var vSlot, .var vHdrL])⟩,
       ⟨[(vNewWords, .int 256)], .base (.call wcU [.var vNewLen])⟩])
    (hbNewLongT : bNewLong.term = .base (.jump bidLongLoop))
    (hndNlU : [vSlot, vSliceObj, vOldWords, vNewLen, vMul2L, vHdrL, vNewWords].Nodup)
    (hbLongLoop : f.block? bidLongLoop = some bLongLoop)
    (hbLongLoopP : bLongLoop.phis = [⟨vIdxL, .int 256, [(.imm 256 0, bidNewLong), (.var vNextLPhi, bidLongBody)]⟩])
    (hbLongLoopB : bLongLoop.body = [⟨[(vCL, .int 1)], .base (.cmp .lt (.var vIdxL) (.var vNewWords))⟩])
    (hbLongLoopT : bLongLoop.term = .base (.br (.var vCL) bidLongBody bidLongExit))
    (hbidLlNe : bidNewLong ≠ bidLongBody)
    (hndLlU : [vSlot, vSliceObj, vOldWords, vNewWords, vIdxL, vCL].Nodup)
    (hbLongBody : f.block? bidLongBody = some bLongBody) (hbLongBodyP : bLongBody.phis = [])
    (hbLongBodyB : bLongBody.body =
      [⟨[(vOffL, .int 256)], .base (.bin .mul (.var vIdxL) (.imm 256 32))⟩,
       ⟨[(vPwL, .int 256)], .base (.call pwU [.var vSliceObj, .var vOffL])⟩,
       ⟨[(vLocL, locTypL)], .base (.call locU [.var vSlot, .var vSlot, .var vIdxL])⟩,
       ⟨[(vSlotIL, .int 256)], .extractConst (.var vLocL) 0⟩,
       ⟨[], .base (.evm .sstore [.var vSlotIL, .var vPwL])⟩,
       ⟨[(vNextLPhi, .int 256)], .base (.bin .add (.var vIdxL) (.imm 256 1))⟩])
    (hbLongBodyT : bLongBody.term = .base (.jump bidLongLoop))
    (hndLbU : [vSlot, vSliceObj, vOldWords, vNewWords, vIdxL, vOffL, vPwL, vLocL, vSlotIL, vNextLPhi].Nodup)
    (hskipLong : skipEmptyJumps f 8 bidLongLoop bidLongExit = some (prevLongExit, bidAfterShort))
    (hbTailJoin : f.block? bidAfterShort = some bTailJoin)
    (hbTJP : bTailJoin.phis = [⟨vStartClear, .int 256, [(.imm 256 0, bidShortStore), (.var vNewWords, prevLongExit)]⟩] ∨
             bTailJoin.phis = [⟨vStartClear, .int 256, [(.var vNewWords, prevLongExit), (.imm 256 0, bidShortStore)]⟩])
    (hbTJB : bTailJoin.body = []) (hbTJT : bTailJoin.term = .base (.jump bidClearLoop))
    (hprevSLNe : bidShortStore ≠ prevLongExit) (hndTJ : [vSlot, vOldWords, vStartClear].Nodup)
    (hbClearLoop : f.block? bidClearLoop = some bClearLoop)
    (hbClearLoopP : bClearLoop.phis = [⟨vIdxC, .int 256, [(.var vStartClear, bidAfterShort), (.var vNextCPhi, bidClearBody)]⟩])
    (hbClearLoopB : bClearLoop.body = [⟨[(vC, .int 1)], .base (.cmp .lt (.var vIdxC) (.var vOldWords))⟩])
    (hbClearLoopT : bClearLoop.term = .base (.br (.var vC) bidClearBody bidClearDone))
    (hbidClNe : bidAfterShort ≠ bidClearBody)
    (hndClU : [vSlot, vOldWords, vStartClear, vIdxC, vC].Nodup)
    (hbClearBody : f.block? bidClearBody = some bClearBody) (hbClearBodyP : bClearBody.phis = [])
    (hbClearBodyB : bClearBody.body =
      [⟨[(vLocC, locTypC)],
         .base (.call locU [.var vSlot, .var vSlot, .var vIdxC])⟩,
       ⟨[(vSlotIC, .int 256)], .extractConst (.var vLocC) 0⟩,
       ⟨[], .base (.evm .sstore [.var vSlotIC, .imm 256 0])⟩,
       ⟨[(vNextCPhi, .int 256)], .base (.bin .add (.var vIdxC) (.imm 256 1))⟩])
    (hbClearBodyT : bClearBody.term = .base (.jump bidClearLoop))
    (hndCbU : [vSlot, vOldWords, vIdxC, vLocC, vSlotIC, vNextCPhi].Nodup)
    (hbClearDone : f.block? bidClearDone = some bClearDone)
    (hbClearDoneP : bClearDone.phis = []) (hbClearDoneB : bClearDone.body = []) (hbClearDoneT : bClearDone.term = .base (.ret []))
    (hok22a : dsStoreTailCheck P S.module b storedLenU wcU lenU pwU locU = some (revU, revN))
    (hrel : StRel G s w st)
    (he : e ∈ G.heap)
    (harg1 : (∃ cStr path xStr, arg1 = .ref (.cell cStr path) ∧ s.cells[cStr]? = some (some xStr) ∧
        xStr.get path = .ok (.agg #[.ptr (e.addr + off), .int len, .int encSize])) ∨
      arg1 = .agg #[.ptr (e.addr + off), .int len, .int encSize])
    (hencEq : encSize = 32 + ((len + 31) / 32) * 32)
    (hfitEnc : off + encSize ≤ e.len) (henc256 : encSize < 2 ^ 256)
    (hwrEnc : ∀ i < encSize, Written G e.block (off + i))
    (hbud : G.req0 + G.spent + 64 < heapBudget)
    (hrun : ExecFunc S I gU [.int 256 slot, .agg [.ptr e.block off, .int 256 len, .int 256 encSize]] st o) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ s' w',
        CellsKeep s.cells.size s s' G G ∧
        ReturnsTo P (specHost regionLen creations) I gN
          #[.ref (.host .storage slot none), arg1] effects rest s w unitValue s' w' ∧
        vals = [] ∧ StRel G s' w' hs') ∧
    (∀ out, o = .halt out →
      ∃ e', ExitsWith P (specHost regionLen creations) I gN
          #[.ref (.host .storage slot none), arg1] effects rest s w e' ∧
        OutMatches out e') := by
  unfold dsStoreTailCheck at hok22a
  -- N inputs, roots, entries
  obtain ⟨hnCfg, hok22b⟩ := guard_jp_ds hok22a; clear hok22a
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnCfg
  obtain ⟨⟨⟨hbInSz, hbRtSz⟩, hbEntSz⟩, hbVals2⟩ := hnCfg
  obtain ⟨entry0, hent0, hok22c⟩ := Option.bind_eq_some_iff.mp hok22b; clear hok22b
  obtain ⟨hentOk, hok22d⟩ := guard_jp_ds hok22c; clear hok22c
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hentOk
  obtain ⟨⟨⟨⟨⟨hspE, hcod⟩, _⟩, _⟩, hpinE⟩, hssCap⟩ := hentOk
  obtain ⟨info⟩ := solStringStorageCapOk_spec hssCap
  have hentFind : b.entries.find? (·.collection == entry0.collection) = some entry0 := by
    have hlen1 : b.entries.toList.length = 1 := by simpa using hbEntSz
    cases h : b.entries.toList with | nil => simp [h] at hlen1 | cons e0 tl =>
    cases tl with | cons _ _ => simp [h] at hlen1 | nil =>
    have he0 : e0 = entry0 := by
      have := Array.getElem?_toList (xs := b.entries) (i := 0)
      rw [h] at this; simp at this; rw [hent0] at this; exact Option.some.inj this
    subst he0
    have hArr : b.entries = #[e0] := Array.toList_inj.mp h
    rw [hArr]; simp
  obtain ⟨hinRtRaw, hok23⟩ := guard_jp_ds hok22d; clear hok22d
  cases hinL : b.inputs.toList with | nil => simp [hinL] at hinRtRaw | cons i0 itl1 =>
  cases itl1 with | nil => simp [hinL] at hinRtRaw | cons i1 itl2 =>
  cases itl2 with | cons _ _ => simp [hinL] at hinRtRaw | nil =>
  cases hrtL : b.roots.toList with | nil => simp [hinL, hrtL] at hinRtRaw | cons rt0 rtl1 =>
  cases rtl1 with | nil => simp [hinL, hrtL] at hinRtRaw | cons rt1 rtl2 =>
  cases rtl2 with | nil => simp [hinL, hrtL] at hinRtRaw | cons rt2 rtl3 =>
  cases rtl3 with | cons _ _ => simp [hinL, hrtL] at hinRtRaw | nil =>
  cases hvi0 : b.values[0]? with | none => simp [hinL, hrtL, hvi0] at hinRtRaw | some vi0 =>
  cases hvi1 : b.values[1]? with | none => simp [hinL, hrtL, hvi0, hvi1] at hinRtRaw | some vi1 =>
  simp only [hinL, hrtL, hvi0, hvi1, Bool.and_eq_true] at hinRtRaw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi0, ht0⟩, hi1⟩, ht1⟩, hty0⟩, _⟩, hty1Raw⟩, hrt0Slot⟩, hrt1Slot⟩, hrt2Slot⟩, _⟩, _⟩, _⟩ := hinRtRaw
  obtain ⟨ti1, ck1, innerTy, hti1, htk1⟩ : ∃ ti1 ck1 innerTy, P.types[vi1.ty]? = some ti1 ∧ ti1.kind = .capability ck1 innerTy := by
    cases h1 : P.types[vi1.ty]? with
    | none => simp [h1] at hty1Raw
    | some ti1 =>
      rw [h1] at hty1Raw; cases h2 : ti1.kind with
      | capability ck1 innerTy => exact ⟨ti1, ck1, innerTy, rfl, h2⟩
      | _ => simp [h2] at hty1Raw
  clear hty1Raw
  have hroots0 : b.roots[0]? = some rt0 := by rw [← Array.getElem?_toList, hrtL]; rfl
  have hroots1 : b.roots[1]? = some rt1 := by rw [← Array.getElem?_toList, hrtL]; rfl
  have hroots2 : b.roots[2]? = some rt2 := by rw [← Array.getElem?_toList, hrtL]; rfl
  -- N blocks nb0..nb12
  obtain ⟨nb0, hnb0, hok24⟩ := Option.bind_eq_some_iff.mp hok23; clear hok23
  obtain ⟨nb1, hnb1, hok25⟩ := Option.bind_eq_some_iff.mp hok24; clear hok24
  obtain ⟨nb2, hnb2, hok26⟩ := Option.bind_eq_some_iff.mp hok25; clear hok25
  obtain ⟨nb3, hnb3, hok27⟩ := Option.bind_eq_some_iff.mp hok26; clear hok26
  obtain ⟨nb4, hnb4, hok28⟩ := Option.bind_eq_some_iff.mp hok27; clear hok27
  obtain ⟨nb5, hnb5, hok29⟩ := Option.bind_eq_some_iff.mp hok28; clear hok28
  obtain ⟨nb6, hnb6, hok30⟩ := Option.bind_eq_some_iff.mp hok29; clear hok29
  obtain ⟨nb7, hnb7, hok31⟩ := Option.bind_eq_some_iff.mp hok30; clear hok30
  obtain ⟨nb8, hnb8, hok32⟩ := Option.bind_eq_some_iff.mp hok31; clear hok31
  obtain ⟨nb9, hnb9, hok33⟩ := Option.bind_eq_some_iff.mp hok32; clear hok32
  obtain ⟨nb10, hnb10, hok34⟩ := Option.bind_eq_some_iff.mp hok33; clear hok33
  obtain ⟨nb11, hnb11, hok35⟩ := Option.bind_eq_some_iff.mp hok34; clear hok34
  obtain ⟨nb12, hnb12, hok36a⟩ := Option.bind_eq_some_iff.mp hok35; clear hok35
  obtain ⟨hpAll, hok36⟩ := guard_jp_ds hok36a; clear hok36a
  simp only [Bool.and_eq_true, Array.isEmpty_iff, and_assoc] at hpAll
  obtain ⟨hp0, hp1, hp2, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12⟩ := hpAll
  -- nb0
  obtain ⟨⟨vSp_0, vSpF_0, vOlF_0, spanN_0, storedLenN_0⟩, hnb0M, hok37⟩ := Option.bind_eq_some_iff.mp hok36; clear hok36
  unfold dsStoreNB0 at hnb0M
  split at hnb0M; swap; · cases hnb0M
  rename_i sid0_0 vSp csSp spanN aSp eSp sid0_1 vSpF fSp sid0_2 vS0N pl0 md0 sid0_3 vS0F fS0
    sid0_4 vOlN csSl storedLenN aSl eSl sid0_5 vOlF fOl sid0_6 v1_0 c1_0 sid0_7 vBitN l0_1 r0_1
    sid0_8 v0_0 c0_0 sid0_9 vEqN l0_2 r0_2 cnd0 t1_0 t2_0 hss0 htm0
  obtain ⟨hnb0C, hnb0MEq⟩ := ite_some_none_eq_some hnb0M
  simp only [Prod.mk.injEq] at hnb0MEq; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hnb0MEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb0C
  obtain ⟨hvSpLt, hvSpFLt, hvS0NLt, hvS0FLt, hvOlNLt, hvOlFLt, hv10Lt, hvBitNLt, hv00Lt, hvEqNLt,
    hnd0N, hcapSpF, htuS0F, htu10, htuBitN, htu00, haSp, hfSpV, hpl0B, hpl0P, hpl0Ty, hfS0V, haSl, hfOlV,
    hc10, hl01V, hr01V, hc00, hl02V, hr02V, hcnd0V, ht10B, ht10A, ht20B, ht20A⟩ := hnb0C
  -- nb2
  obtain ⟨wcN_0, hnb2M, hok38⟩ := Option.bind_eq_some_iff.mp hok37; clear hok37
  unfold dsStoreNB2 at hnb2M
  split at hnb2M; swap; · cases hnb2M
  rename_i sid2_0 vW0_2 csW2 wcN aW2 eW2 sid2_1 vW1_2 fW0_2 t3_2 hss2 htm2
  obtain ⟨hnb2C, hnb2MEq⟩ := ite_some_none_eq_some hnb2M
  subst hnb2MEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hnb2C
  obtain ⟨hvW02Lt, hvW12Lt, hnd2N, haW2, hfW02V, ht32B, ht32A⟩ := hnb2C
  -- nb3
  obtain ⟨⟨vOldW_0, vNewLen_0, lenN_0⟩, hnb3M, hok39⟩ := Option.bind_eq_some_iff.mp hok38; clear hok38
  unfold dsStoreNB3 at hnb3M
  split at hnb3M; swap; · cases hnb3M
  rename_i pOldW sid3_0 vOldW fOld3 sid3_1 vMS3 plSp3 sid3_2 vLenU3 csL3 lenN aL3 eL3
    sid3_3 vLen256_3 sc3 toTy3 sid3_4 vNewLen fL256_3 sid3_5 vZ0_3 c0_3 sid3_6 vZ1_3 fZ0_3
    sid3_7 plR0_3 svZ3 sid3_8 v32_3 c32_3 sid3_9 vLt3 l3_1 r3_1 cnd3 t4_3 t5_3 hp3L hss3 htm3
  obtain ⟨hnb3C, hnb3MEq⟩ := ite_some_none_eq_some hnb3M
  simp only [Prod.mk.injEq] at hnb3MEq; obtain ⟨rfl, rfl, rfl⟩ := hnb3MEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb3C
  obtain ⟨hpOldWLt, hvOldWLt, hvMS3Lt, hvLenU3Lt, hvLen256Lt, hvNewLenLt, hvZ03Lt, hvZ13Lt, hv323Lt, hvLt3Lt,
    hnd3N, htuLenU3, htoTy3, htuLen256, htuNewLen, htu323, hfOld3V, hplSp3B, hplSp3P, haL3, hsc3V, hfL256V,
    hc03, hfZ03V, hplR03B, hplR03P, hsvZ3V, hc323, hl31V, hr31V, hcnd3V, ht43B, ht43A, ht53B, ht53A⟩ := hnb3C
  -- nb4
  obtain ⟨pwN_0, hnb4M, hok40a⟩ := Option.bind_eq_some_iff.mp hok39; clear hok39
  unfold dsStoreNB4 at hnb4M
  split at hnb4M; swap; · cases hnb4M
  rename_i sid4_0 v0_4 c0_4 sid4_1 vMS4 plSp4 sid4_2 vPw4 csP4 pwN aP4 eP4 sid4_3 acc4
    sid4_4 v2_4 c2_4 sid4_5 vMul4 l4_1 r4_1 sid4_6 vOr4 l4_2 r4_2 sid4_7 plS0_4 svOr4
    sid4_8 vU0_4 cu0_4 sid4_9 vU1_4 fu0_4 t6_4 hss4 htm4
  obtain ⟨hnb4C, hnb4MEq⟩ := ite_some_none_eq_some hnb4M
  subst hnb4MEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb4C
  obtain ⟨hv04Lt, hvMS4Lt, hvPw4Lt, hv24Lt, hvMul4Lt, hvOr4Lt, hvU04Lt, hvU14Lt,
    hnd4N, htu24, htuPw4, htuMul4, hc04, hplSp4B, hplSp4P, haP4, hacc4, hc24, hl41V, hr41V,
    hl42V, hr42V, hplS04B, hplS04P, hplS04Ty, hsvOr4V, hcu04, hfu04V, ht64B, ht64A⟩ := hnb4C
  subst acc4
  -- Remaining blocks & callees
  obtain ⟨hrestOk, hslOk⟩ := guard_jp_ds hok40a; clear hok40a
  simp only [Bool.and_eq_true, and_assoc] at hrestOk
  obtain ⟨hnb1Ok, hnb5Ok, hnb6Ok, hnb7Ok, hnb8Ok, hnb9Ok, hnb10Ok, hnb11Ok, hnb12Ok,
    hspanOk, hwcOk, hlenOk, hpwOk, hlocOk⟩ := hrestOk
  -- Destructure nb1, nb5, nb6, nb7, nb8, nb9, nb10, nb11, nb12
  split at hnb1Ok; swap; · cases hnb1Ok
  rename_i sid1_0 vZ0_1 c0_1 sid1_1 vZ1_1 fZ0_1 t3_1 hss1 htm1
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hnb1Ok
  obtain ⟨hvZ01Lt, hvZ11Lt, hnd1N, hc01, hfZ01V, ht31B, ht31A⟩ := hnb1Ok
  split at hnb5Ok; swap; · cases hnb5Ok
  rename_i sid5_0 v2_5 c2_5 sid5_1 vMul5 l5_1 r5_1 sid5_2 v1_5 c1_5 sid5_3 vHdr5 l5_2 r5_2
    sid5_4 plS0_5 svHdr5 sid5_5 vU0_5 cu0_5 sid5_6 vNw5 csW5 wN5 aW5 eW5 sid5_7 vNwF5 fNw5
    sid5_8 plR0_5 svNw5 sid5_9 vU1_5 cu1_5 sid5_10 v0_5 c0_5 sid5_11 v0F_5 f0_5 sid5_12 plR1_5 sv0_5 t7_5 hss5 htm5
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb5Ok
  obtain ⟨hv25Lt, hvMul5Lt, hv15Lt, hvHdr5Lt, hvU05Lt, hvNw5Lt, hvNwF5Lt, hvU15Lt, hv05Lt, hv0F5Lt,
    hnd5N, htu25, htuMul5, htu15, hc25, hl51V, hr51V, hc15, hl52V, hr52V,
    hplS05B, hplS05P, hplS05Ty, hsvHdr5V, hcu05, hwN5Eq, haW5, hfNw5V,
    hplR05B, hplR05P, hsvNw5V, hcu15, hc05, hf05V, hplR15B, hplR15P, hsv05V, ht75B, ht75A⟩ := hnb5Ok
  subst wN5
  split at hnb6Ok; swap; · cases hnb6Ok
  rename_i sid6_0 vSc6 plR0_6 md6 sid6_1 vScF6 fSc6 sid6_2 plR2_6 svSc6 t10_6 hss6 htm6
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb6Ok
  obtain ⟨hvSc6Lt, hvScF6Lt, hnd6N, hplR06B, hplR06P, hfSc6V, hplR26B, hplR26P, hsvSc6V, ht106B, ht106A⟩ := hnb6Ok
  split at hnb7Ok; swap; · cases hnb7Ok
  rename_i sid7_0 vI7 plR1_7 md7a sid7_1 vIF7 fI7 sid7_2 vNw7 plR0_7 md7b sid7_3 vLt7 l7 r7 cnd7 t8 t9 hss7 htm7
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb7Ok
  obtain ⟨hvI7Lt, hvIF7Lt, hvNw7Lt, hvLt7Lt, hnd7N, htuIF7, _, hplR17B, hplR17P, hfI7V,
    hplR07B, hplR07P, hl7V, hr7V, hcnd7V, ht8B, ht8A, ht9B, ht9A⟩ := hnb7Ok
  split at hnb8Ok; swap; · cases hnb8Ok
  rename_i sid8_0 vI0_8 plR1a_8 md8a sid8_1 vIF0_8 fI0_8 sid8_2 v32_8 c32_8 sid8_3 vOff_8 l8_1 r8_1
    sid8_4 vMS_8 plSp_8 sid8_5 vPw_8 csPw_8 pN8 aPw_8 ePw_8 sid8_6 vKey_8 plR1b_8 md8b
    sid8_7 plEnt_8 svPw_8 sid8_8 vU0_8 cu0_8 sid8_9 v1_8 c1_8 sid8_10 vI1_8 plR1c_8 md8c
    sid8_11 vNxt_8 l8_2 r8_2 sid8_12 vNxtF_8 fNxt_8 sid8_13 plR1d_8 svNxt_8 sid8_14 vU1_8 cu1_8 t7_8 hss8 htm8
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb8Ok
  obtain ⟨hvI08Lt, hvIF08Lt, hv328Lt, hvOff8Lt, hvMS8Lt, hvPw8Lt, hvKey8Lt, hvU08Lt, hv18Lt, hvI18Lt,
    hvNxt8Lt, hvNxtF8Lt, hvU18Lt, hnd8N, htuIF08, _, htuI18, _,
    hplR1a8B, hplR1a8P, hfI08V, hc328, hl81V, hr81V, hplSp8B, hplSp8P, hpN8Eq, haPw8,
    hplR1b8B, hplR1b8P, hplEnt8B, hplEnt8P, hplEnt8Ty, hsvPw8V, hcu08, hc18,
    hplR1c8B, hplR1c8P, hl82V, hr82V, hfNxt8V, hplR1d8B, hplR1d8P, hsvNxt8V, hcu18, ht78B, ht78A⟩ := hnb8Ok
  subst pN8
  split at hnb9Ok; swap; · cases hnb9Ok
  rename_i sid9_0 acc9 sid9_1 vU0_9 cu0_9 sid9_2 vU1_9 fu0_9 t6_9 hss9 htm9
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb9Ok
  obtain ⟨hvU09Lt, hvU19Lt, hnd9N, hacc9, hcu09, hfu09V, ht69B, ht69A⟩ := hnb9Ok
  subst acc9
  split at hnb10Ok; swap; · cases hnb10Ok
  rename_i sid10_0 vI10 plR2_10 md10 sid10_1 vIF10 fI10 sid10_2 vLt10 l10 r10 cnd10 t11 t12 hss10 htm10
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb10Ok
  obtain ⟨hvI10Lt, hvIF10Lt, hvLt10Lt, hnd10N, htuIF10, _, hplR210B, hplR210P, hfI10V, hl10V, hr10V, hcnd10V,
    ht11B, ht11A, ht12B, ht12A⟩ := hnb10Ok
  split at hnb11Ok; swap; · cases hnb11Ok
  rename_i sid11_0 v0_11 c0_11 sid11_1 vKey11 plR2a_11 md11a sid11_2 plEnt11 sv0_11 sid11_3 vU0_11 cu0_11
    sid11_4 v1_11 c1_11 sid11_5 vI1_11 plR2b_11 md11b sid11_6 vNxt11 l11 r11 sid11_7 vNxtF11 fNxt11
    sid11_8 plR2c_11 svNxt11 sid11_9 vU1_11 cu1_11 t10_11 hss11 htm11
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb11Ok
  obtain ⟨hv011Lt, hvKey11Lt, hvU011Lt, hv111Lt, hvI111Lt, hvNxt11Lt, hvNxtF11Lt, hvU111Lt,
    hnd11N, htuI111, _, hc011, hplR2a11B, hplR2a11P, hplEnt11B, hplEnt11P, hplEnt11Ty, hsv011V,
    hcu011, hc111, hplR2b11B, hplR2b11P, hl11V, hr11V, hfNxt11V, hplR2c11B, hplR2c11P, hsvNxt11V,
    hcu111, ht1011B, ht1011A⟩ := hnb11Ok
  split at hnb12Ok; swap; · cases hnb12Ok
  rename_i sid12_0 vU0_12 cu0_12 hss12 htm12
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnb12Ok
  obtain ⟨hvU012Lt, hcu012⟩ := hnb12Ok
  -- ================================================================
  -- Step 1: Enter U (b0 -> b1 -> bSpan -> bSpanStore -> bAfterSpan -> bLoadOld) & N (enter -> nb0[0..1])
  -- ================================================================
  have hnf : NoFlags b := simpleNoFlags_noFlags hbNoFl
  have hobjN0 : ∀ e' ∈ G.objs, e'.cell < s.cells.size := objs_lt_cells_ds hrel
  obtain ⟨_, hmemHi⟩ := hrel.heap.inMem e he
  have hmemLt := hrel.heap.memLt
  simp only [UInt256.size] at hmemLt
  have hlen256 : len < 2 ^ 256 := by omega
  have hoff32Lt : off + 32 < 2 ^ 256 := by omega
  have haddr32Lt : (e.addr + off) + 32 < 2 ^ 256 := by omega
  have hfitPayload : (off + 32) + len ≤ e.len := by omega
  have hbaseOffLt : (off + 32) + len < 2 ^ 256 := by omega
  have hwrPayload : ∀ j < len, Written G e.block ((off + 32) + j) := fun j hj => by
    have := hwrEnc (32 + j) (by omega)
    simpa [Nat.add_assoc] using this
  -- Enter U
  cases hrun with
  | mk huf' hb0' hbind0 hblks0 =>
    rw [huf] at huf'; cases huf'
    rw [hb0Head] at hb0'; cases hb0'
    rw [hfParams] at hbind0
    have hslot : slot < 2 ^ 256 := by
      unfold bindVals at hbind0
      simp only [List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons, List.zip_nil_left,
        List.all_cons, List.all_nil, Bool.and_true, Bool.true_and] at hbind0
      split at hbind0; swap; · cases hbind0
      rename_i hfits
      have hfit0 : Fe.Sonatina.H.Val.fitsIn S.module.structs (.int 256 slot) (.int 256) = true :=
        ((Bool.and_eq_true _ _).mp hfits).1
      simpa [Fe.Sonatina.H.Val.fitsIn] using hfit0
    have henv0 := bindVals_two_eq hbind0
    rw [henv0] at hblks0
    -- b0: objAlloc sliceTy
    have hb0Id : f.block? b0.id = some b0 := by
      cases h : f.blocks with
      | nil => simp [h] at hb0Head
      | cons b0' tl => simp [h] at hb0Head; subst hb0Head; simp [HFunc.block?, h]
    obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body hb0Id hb0P hblks0
    rw [hb0B] at hbm0
    obtain ⟨slName0, rfl, hslLu0⟩ := isPairI256Struct_spec hslicePair
    obtain ⟨_, hslSz0, _⟩ := pairI256_info hslLu0
    obtain ⟨addrObj, freshObj, envU1, hfreshObj, hbvU1, hbm0'⟩ := hbody_objAlloc_step hbm0 hslSz0
    have henvU1 := bindVals_one_eq hbvU1; subst henvU1
    have hbo0 := hbody_nil_eq hbm0'; subst hbo0; dsimp only at hres0
    let objBlk : Nat := st.blocks.size
    let st1 : Fe.Sonatina.H.State := st.allocObj 64 addrObj freshObj
    have hrelSt1 : StRel G s w st1 :=
      StRel.keepBlocks hrel rfl rfl (by simp [st1, Fe.Sonatina.H.State.allocObj])
        (fun k hk => by simp [st1, Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hk])
    have hobj1 : ObjBlock st1 objBlk 64 :=
      ⟨{ size := 64, bytes := (freshObj.map Fe.Sonatina.H.MByte.unw).toArray, addr := addrObj, kind := .obj },
        by simp [st1, objBlk, Fe.Sonatina.H.State.allocObj], rfl, rfl, by simp [hfreshObj], by decide⟩
    -- b1 -> bSpan -> bSpanStore -> bAfterSpan -> bLoadOld
    have hblks1 := hblocks_jump_next_ds hb0T hres0
    obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1P hblks1
    rw [hb1B] at hbm1; have hbo1 := hbody_nil_eq hbm1; subst hbo1; dsimp only at hres1
    have hblksSpan := hblocks_jump_next_ds hb1T hres1
    obtain ⟨boSp, hbmSp, hresSp⟩ := hblocks_step_body hbSpan hbSpanP hblksSpan
    rw [hbSpanB] at hbmSp
    let envSp0 : HEnv := ((({} : HEnv).insert vSlot (.int 256 slot)).insert vStr (.agg [.ptr e.block off, .int 256 len, .int 256 encSize])).insert vSliceObj (.ptr objBlk 0)
    have hSp0_str : envSp0[vStr]? = some (.agg [.ptr e.block off, .int 256 len, .int 256 encSize]) := by
      simp only [envSp0, env_get_ne (nodup_ne_ds hnd0U (i := 2) (j := 1) rfl rfl (by decide)),
        Std.TreeMap.getElem?_insert_self]
    have hSp0_slot : envSp0[vSlot]? = some (.int 256 slot) := by
      simp only [envSp0, env_get_ne (nodup_ne_ds hnd0U (i := 2) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hnd0U (i := 1) (j := 0) rfl rfl (by decide)), Std.TreeMap.getElem?_insert_self]
    have hSp0_obj : envSp0[vSliceObj]? = some (.ptr objBlk 0) := by
      simp only [envSp0, Std.TreeMap.getElem?_insert_self]
    obtain ⟨envSp1, hbvSp1, hbmSp1⟩ := hbody_step_ok_ds (vals := [.ptr e.block off]) (st1 := st1) hbmSp (by
      show stepInst S.ctx I envSp0 st1 _ = _
      simp only [stepInst, evalOp, hSp0_str, List.getElem?_cons_zero])
    have henvSp1 := bindVals_one_eq hbvSp1; subst henvSp1
    obtain ⟨envSp2, hbvSp2, hbmSp2⟩ := hbody_step_ok_ds (vals := [.ptr e.block (off + 32)]) (st1 := st1) hbmSp1 (by
      simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.ptrBin, Nat.mod_eq_of_lt hoff32Lt,
        Option.getD_some, ↓reduceIte]; rfl)
    have henvSp2 := bindVals_one_eq hbvSp2; subst henvSp2
    obtain ⟨envSp3, hbvSp3, hbmSp3⟩ := hbody_step_ok_ds (vals := [.int 256 len]) (st1 := st1) hbmSp2 (by
      show stepInst S.ctx I ((envSp0.insert vPtrSp (.ptr e.block off)).insert vDataPtr (.ptr e.block (off + 32))) st1 _ = _
      simp only [stepInst, evalOp,
        env_get_ne (nodup_ne_ds hndSpanU (i := 4) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndSpanU (i := 3) (j := 1) rfl rfl (by decide)),
        hSp0_str, List.getElem?_cons_succ, List.getElem?_cons_zero])
    have henvSp3 := bindVals_one_eq hbvSp3; subst henvSp3
    have hboSp := hbody_nil_eq hbmSp3; subst hboSp; dsimp only at hresSp
    have hblksSt := hblocks_jump_next_ds hbSpanT hresSp
    obtain ⟨boSt, hbmSt, hresSt⟩ := hblocks_step_body hbSpanStore hbSpanStoreP hblksSt
    rw [hbSpanStoreB] at hbmSt
    obtain ⟨slName, rfl, hslLu⟩ := isPairI256Struct_spec hslPair
    obtain ⟨hslHT, hslSz, _⟩ := pairI256_info hslLu
    let envSt0 : HEnv := ((envSp0.insert vPtrSp (.ptr e.block off)).insert vDataPtr (.ptr e.block (off + 32))).insert vStrLen (.int 256 len)
    have hSt0_slot : envSt0[vSlot]? = some (.int 256 slot) := by
      simp only [envSt0,
        env_get_ne (nodup_ne_ds hndSpanU (i := 5) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndSpanU (i := 4) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndSpanU (i := 3) (j := 0) rfl rfl (by decide))]; exact hSp0_slot
    have hSt0_obj : envSt0[vSliceObj]? = some (.ptr objBlk 0) := by
      simp only [envSt0,
        env_get_ne (nodup_ne_ds hndSpanU (i := 5) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndSpanU (i := 4) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne_ds hndSpanU (i := 3) (j := 2) rfl rfl (by decide))]; exact hSp0_obj
    have hSt0_dp : envSt0[vDataPtr]? = some (.ptr e.block (off + 32)) := by
      simp only [envSt0, env_get_ne (nodup_ne_ds hndSpanU (i := 5) (j := 4) rfl rfl (by decide)),
        Std.TreeMap.getElem?_insert_self]
    have hSt0_len : envSt0[vStrLen]? = some (.int 256 len) := by
      simp only [envSt0, Std.TreeMap.getElem?_insert_self]
    obtain ⟨envSt1, hbvSt1, hbmSt1⟩ := hbody_step_ok_ds (vals := [.agg [.ptr e.block (off + 32), .int 256 len]]) (st1 := st1) hbmSt (by
      show stepInst S.ctx I envSt0 st1 _ = _
      simp only [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, List.mapM_cons, List.mapM_nil,
        hSt0_dp, hSt0_len, Fe.Sonatina.H.HSection.ctx, hslHT, Fe.Sonatina.Ty.fieldTys, hslLu,
        Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.H.Val.fitsIn, hoff32Lt, hlen256, decide_true,
        Bool.and_true, beq_self_eq_true, Bind.bind, Option.bind, Pure.pure]; rfl)
    have henvSt1 := bindVals_one_eq hbvSt1; subst henvSt1
    have hrangeObj : st1.range (.ptr objBlk 0) 64 = some (.at objBlk 0) := by
      obtain ⟨blkD, hget1, _, hlenD, _, _⟩ := hobj1
      simp [Fe.Sonatina.H.State.range, hget1, hlenD]
    let st2 : Fe.Sonatina.H.State :=
      st1.write (.at objBlk 0) (Fe.Sonatina.H.Val.agg [.ptr e.block (off + 32), .int 256 len]).cells
    obtain ⟨envSt2, hbvSt2, hbmSt2⟩ := hbody_step_ok_ds (vals := []) (st1 := st2) hbmSt1 (by
      show stepInst S.ctx I (envSt0.insert vSlAgg (.agg [.ptr e.block (off + 32), .int 256 len])) st1 _ = _
      simp only [stepInst, evalOp,
        env_get_ne (nodup_ne_ds hndStU (i := 4) (j := 1) rfl rfl (by decide)), hSt0_obj,
        Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.HSection.ctx, hslHT, hslSz, hrangeObj,
        Fe.Sonatina.Ty.fieldTys, hslLu, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.H.Val.fitsIn,
        Fe.Sonatina.H.Val.isScalar, hoff32Lt, hlen256, decide_true, Bool.and_true,
        beq_self_eq_true, ↓reduceIte]; rfl)
    have henvSt2 : envSt2 = envSt0.insert vSlAgg (.agg [.ptr e.block (off + 32), .int 256 len]) := by
      simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil,
        Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at hbvSt2
      exact hbvSt2.symm
    subst henvSt2
    have hboSt := hbody_nil_eq hbmSt2; subst hboSt; dsimp only at hresSt
    have hblksAs := hblocks_jump_next_ds hbSpanStoreT hresSt
    obtain ⟨boAs, hbmAs, hresAs⟩ := hblocks_step_body hbAfterSpan hbAfterSpanP hblksAs
    rw [hbAfterSpanB] at hbmAs; have hboAs := hbody_nil_eq hbmAs; subst hboAs; dsimp only at hresAs
    have hblksLo := hblocks_jump_next_ds hbAfterSpanT hresAs
    -- Preserve StRel and ObjBlock across st2!
    have hrelSt2 : StRel G s w st2 :=
      StRel.keepBlocks hrel rfl rfl
        (by simp [st2, st1, Fe.Sonatina.H.write_blocks_size, Fe.Sonatina.H.State.allocObj])
        (fun k hk => by
          show (st1.write (.at objBlk 0) _).blocks[k]? = st.blocks[k]?
          rw [Fe.Sonatina.H.write_blocks_get?]
          have hne : k ≠ objBlk := Nat.ne_of_lt hk
          simp [st1, Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hk, hne])
    obtain ⟨hobj2, hwrObj0, hwrObj1, hldObj0, hldObj1⟩ :=
      tempSlice_store_loads (b := e.block) (o := off + 32) (len := len) hobj1 hoff32Lt hlen256
    let envLo0 : HEnv := envSt0.insert vSlAgg (.agg [.ptr e.block (off + 32), .int 256 len])
    have hLo0_slot : envLo0[vSlot]? = some (.int 256 slot) := by
      simp only [envLo0, env_get_ne (nodup_ne_ds hndStU (i := 4) (j := 0) rfl rfl (by decide))]; exact hSt0_slot
    have hLo0_obj : envLo0[vSliceObj]? = some (.ptr objBlk 0) := by
      simp only [envLo0, env_get_ne (nodup_ne_ds hndStU (i := 4) (j := 1) rfl rfl (by decide))]; exact hSt0_obj
    -- Enter N: push 3 root cells cR0, cR1, cR2 (+ optional materialize cell for owned DynString) + call dynStringSpanRefN -> push cSl
    obtain ⟨s1, cStr, path, xStr, hEnt0, hs1Ge, hcStrS1, hgetPath, hrelS1Fn, hckS1Fn⟩ :=
      enterDynStringStore (regionLen := regionLen) (creations := creations) (I := I)
        hbn hbPC hbNoFl hbVals2 hinL hrtL hvi0 hvi1
        hi0 (inputTarget_beq_val_ds ht0) hty0 hi1 (inputTarget_beq_val_ds ht1) hti1 htk1
        hrt0Slot hrt1Slot hrt2Slot harg1
    let cR0 : Nat := s.cells.size
    let cR1 : Nat := s.cells.size + 1
    let cR2 : Nat := s.cells.size + 2
    let cSl : Nat := s1.cells.size
    let fr0 : Frame := ((frame0 gN b effects s.cells.size).setVal 0 (.ref (.host .storage slot none))).setVal 1 (.ref (.cell cStr path))
    have hrelS1 : StRel G s1 w st2 := hrelS1Fn G w st2 hrelSt2
    have hckS1 : CellsKeep s.cells.size s s1 G G := hckS1Fn G hobjN0
    have hfr0F : fr0.func = gN := rfl
    have hfr0B : fr0.body = b := rfl
    have hfr0Blk : fr0.block = 0 := by simp [fr0, Frame.setVal, frame0, hbEnt]
    have hfr0St : fr0.stmt = 0 := rfl
    have hfr0W : fr0.work = [] := rfl
    have hfr0Pend : fr0.pending = none := rfl
    have hfr0Sz : fr0.env.size = b.values.size := by simp [fr0, Frame.setVal, frame0]
    have hfr0Sess : fr0.sessions = #[] := rfl
    have hfr0Bor : fr0.borrows = #[] := rfl
    have hfr0_0 : fr0.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [setVal_env_ne (by decide : (0 : Nat) ≠ 1)]
      exact setVal_env_self (by show (frame0 gN b effects s.cells.size).env.size > 0; simp only [frame0, Array.size_replicate]; omega)
    have hfr0_1 : fr0.env[1]? = some (some (.ref (.cell cStr path))) :=
      setVal_env_self (by show ((frame0 gN b effects s.cells.size).setVal 0 _).env.size > 1; simp only [Frame.setVal, frame0, Array.size_setIfInBounds, Array.size_replicate]; omega)
    have hrtSlotK : ∀ (rt : RootInfo), isRootSlot rt = true → (∃ k, rt.kind = .localSlot k) ∨ (∃ k, rt.kind = .paramPlace k) := by
      intro rt h; unfold isRootSlot at h; cases hk : rt.kind <;> simp [hk] at h
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    have hfr0_r0 : fr0.roots[0]? = some (some (.cell cR0 [])) := by
      have hpre : (frame0 gN b effects s.cells.size).roots[0]? = some (some (.cell cR0 [])) := by
        rcases hrtSlotK rt0 hrt0Slot with ⟨_, hk0⟩ | ⟨_, hk0⟩ <;>
          simp [frame0, rootsFrom, rootRefAt, allocRoot, hrtL, hk0, cR0]
      exact setVal_rootK_ds hroots0 hrt0Slot (setVal_rootK_ds hroots0 hrt0Slot hpre)
    have hfr0_r1 : fr0.roots[1]? = some (some (.cell cR1 [])) := by
      have hpre : (frame0 gN b effects s.cells.size).roots[1]? = some (some (.cell cR1 [])) := by
        rcases hrtSlotK rt0 hrt0Slot with ⟨_, hk0⟩ | ⟨_, hk0⟩ <;>
        rcases hrtSlotK rt1 hrt1Slot with ⟨_, hk1⟩ | ⟨_, hk1⟩ <;>
          simp [frame0, rootsFrom, rootRefAt, allocRoot, hrtL, hk0, hk1, cR1]
      exact setVal_rootK_ds hroots1 hrt1Slot (setVal_rootK_ds hroots1 hrt1Slot hpre)
    have hfr0_r2 : fr0.roots[2]? = some (some (.cell cR2 [])) := by
      have hpre : (frame0 gN b effects s.cells.size).roots[2]? = some (some (.cell cR2 [])) := by
        rcases hrtSlotK rt0 hrt0Slot with ⟨_, hk0⟩ | ⟨_, hk0⟩ <;>
        rcases hrtSlotK rt1 hrt1Slot with ⟨_, hk1⟩ | ⟨_, hk1⟩ <;>
        rcases hrtSlotK rt2 hrt2Slot with ⟨_, hk2⟩ | ⟨_, hk2⟩ <;>
          simp [frame0, rootsFrom, rootRefAt, allocRoot, hrtL, hk0, hk1, hk2, cR2]
      exact setVal_rootK_ds hroots2 hrt2Slot (setVal_rootK_ds hroots2 hrt2Slot hpre)
    have hSt0 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid0_0, .define vSp (.call csSp spanN aSp eSp)⟩,
          ⟨sid0_1, .define vSpF (.forward fSp)⟩,
          ⟨sid0_2, .define vS0N (.load pl0 md0)⟩,
          ⟨sid0_3, .define vS0F (.forward fS0)⟩,
          ⟨sid0_4, .define vOlN (.call csSl storedLenN aSl eSl)⟩,
          ⟨sid0_5, .define vOlF (.forward fOl)⟩,
          ⟨sid0_6, .define v1_0 (.const c1_0)⟩,
          ⟨sid0_7, .define vBitN (.binary .bitAnd l0_1 r0_1)⟩,
          ⟨sid0_8, .define v0_0 (.const c0_0)⟩,
          ⟨sid0_9, .define vEqN (.binary (.comp .eq) l0_2 r0_2)⟩][k]? = some st_k) →
        nb0.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
    have hSt0End : nb0.statements[10]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
    -- nb0[0]: vSp = span#ref(v1)
    obtain ⟨heSp, hmaSp⟩ := mapM_args_1_ds (fr := fr0) haSp hfr0_1
    subst heSp
    have hspanBody : (nBodyOf P spanN).isSome = true := by
      unfold dynStringSpanRefNOk at hspanOk; simp only [Bool.and_eq_true] at hspanOk
      cases h : bodyOf P spanN with
      | none => simp [h] at hspanOk
      | some _ => simp [bodyOf] at h; cases h1 : nBodyOf P spanN with | none => simp [h1] at h | some _ => rfl
    obtain ⟨rtSl, suspSpan, ⟨frSp0, hentSp, hstepsSp⟩, hslideSpan⟩ :=
      dynStringSpanRefN_path_sound (regionLen := regionLen) (creations := creations) (I := I)
        (caller := { fr0 with work := [], pending := some ⟨.define vSp, #[]⟩ })
        (resV := vSp) (c0 := cStr) (addr := e.addr + off) (len := len) (enc := encSize)
        (path := path) (x := xStr) (s := s1) (w := w) (rest := rest)
        hspanOk haddr32Lt hcStrS1 hgetPath rfl (by simp [hfr0Sess])
        (by rw [show ({ fr0 with work := [], pending := some ⟨.define vSp, #[]⟩ } : Frame).env.size = fr0.env.size from rfl, hfr0Sz]; exact hvSpLt)
        hnf ⟨nb0, _, by rw [show ({ fr0 with work := [], pending := some ⟨.define vSp, #[]⟩ } : Frame).body = b from rfl,
          show ({ fr0 with work := [], pending := some ⟨.define vSp, #[]⟩ } : Frame).block = 0 from hfr0Blk]; exact hnb0, hSt0 0 _ rfl⟩
    have hN0_0 := steps_call_proj_yield
      ⟨hfr0B ▸ hnf, by rw [hfr0B, hfr0Blk]; exact hnb0, by rw [hfr0St]; exact hSt0 0 _ rfl, hfr0W⟩
      hmaSp hspanBody hentSp hstepsSp
    let s2 : InterpState :=
      { s1 with cells := s1.cells.push (some (.agg #[.ptr ((e.addr + off) + 32), .int len])), tys := s1.tys.push rtSl.ty }
    have hs1Sz : s1.cells.size = cSl := rfl
    let fr0_1 : Frame := ({ fr0 with work := [], pending := none, sessions := #[(vSp, suspSpan, #[])] }.setVal vSp (.ref (.cell cSl []))).succ
    have hfr0_1Eq : ({ { fr0 with work := [], pending := some ⟨.define vSp, #[]⟩ } with
        pending := none, sessions := ({ fr0 with work := [], pending := some ⟨.define vSp, #[]⟩ }).sessions.push (vSp, suspSpan, #[]) }.setVal vSp (.ref (.cell s1.cells.size []))).succ = fr0_1 := by
      simp only [fr0_1, hfr0Sess, hs1Sz]; rfl
    rw [hfr0_1Eq] at hN0_0
    have hrelS2 : StRel G s2 w st2 := stRel_pushCell_fresh_ds hrelS1
    have hckS2 : CellsKeep s.cells.size s s2 G G :=
      cellsKeep_pushCell_some_ds hckS1 (by omega) (fun e' he' => Nat.lt_of_lt_of_le (hobjN0 e' he') (by omega))
    have hcR0Lt2 : cR0 < s2.cells.size := by simp [s2, cR0]; omega
    have hcR1Lt2 : cR1 < s2.cells.size := by simp [s2, cR1]; omega
    have hcR2Lt2 : cR2 < s2.cells.size := by simp [s2, cR2]; omega
    have hcSlLt2 : cSl < s2.cells.size := by simp [s2, cSl]
    have hcSl2 : s2.cells[cSl]? = some (some (.agg #[.ptr (e.addr + (off + 32)), .int len])) := by
      simp [s2, ← hs1Sz, Nat.add_assoc]
    -- nb0[1..3]: forward vSpF, load slot0, forward vS0F
    have h01Sz : fr0_1.env.size = b.values.size := by
      simp only [fr0_1, succ_setVal_env_size, hfr0Sz]
    have hN0_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr0_1) (rest := rest) (s := s2) (w := w)
      ⟨hfr0B ▸ hnf, by show fr0.body.blocks[fr0.block]? = _; rw [hfr0B, hfr0Blk]; exact hnb0,
       by show nb0.statements[fr0.stmt + 1]? = _; rw [hfr0St]; exact hSt0 1 _ rfl, rfl⟩
      (by rw [hfSpV]; exact succ_setVal_env_self (fr := { fr0 with work := [], pending := none, sessions := #[(vSp, suspSpan, #[])] }) (by rw [show ({ fr0 with work := [], pending := none, sessions := #[(vSp, suspSpan, #[])] } : Frame).env.size = fr0.env.size from rfl, hfr0Sz]; exact hvSpLt))
      (by rw [h01Sz]; exact hvSpFLt)
    let fr0_2 := (fr0_1.setVal vSpF (.ref (.cell cSl []))).succ
    -- U: bLoadOld[0..1]: sload slot -> slot0, stored_len(slot0)
    obtain ⟨boLo, hbmLo, hresLo⟩ := hblocks_step_body hbLoadOld hbLoadOldP hblksLo
    rw [hbLoadOldB] at hbmLo
    let slot0 := (slotWord I w.accounts (UInt256.ofNat slot)).toNat
    have hslot0Lt : slot0 < 2 ^ 256 := (slotWord I w.accounts (UInt256.ofNat slot)).val.isLt
    have hsl0Eq : (slotWord I st2.world.accounts (UInt256.ofNat slot)).toNat = slot0 := by
      simp only [slot0, hrelSt2.world.1]
    obtain ⟨envLo1, hbvLo1, hbmLo1⟩ := hbody_step_ok_ds (vals := [.int 256 slot0]) (st1 := st2) hbmLo (by
      show stepInst S.ctx I envLo0 st2 _ = _
      rw [← hsl0Eq]; exact stepInst_sload hLo0_slot)
    have henvLo1 := bindVals_one_eq hbvLo1; subst henvLo1
    obtain ⟨oSl, hcSlU, hbmLo2⟩ := hbody_call_out_ds (vs := [.int 256 slot0]) hbmLo1 (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
    -- N: nb0[2..4]: load slot0, forward vS0F, call stored_len
    have hN0_2 : Steps P (specHost regionLen creations) I ⟨fr0_2 :: rest⟩ s2 w
        ⟨(fr0_2.setVal vS0N (.int slot0)).succ :: rest⟩ s2 w :=
      steps_load_solStringHead (hfr0B ▸ info)
        ⟨hfr0B ▸ hnf, by show fr0.body.blocks[fr0.block]? = _; rw [hfr0B, hfr0Blk]; exact hnb0,
         by show nb0.statements[fr0.stmt + 1 + 1]? = _; rw [hfr0St]; exact hSt0 2 _ rfl, rfl⟩
        (pb_beq_cap_ds hpl0B) (path_beq_f00_ds hpl0P) hpl0Ty
        (by rw [succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 3) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 2) rfl rfl (by decide))]; exact hfr0_0)
        (by rw [succ_setVal_env_size, h01Sz]; exact hvS0NLt)
    let fr0_3 := (fr0_2.setVal vS0N (.int slot0)).succ
    have hN0_3 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr0_3) (rest := rest) (s := s2) (w := w)
      ⟨hfr0B ▸ hnf, by show fr0.body.blocks[fr0.block]? = _; rw [hfr0B, hfr0Blk]; exact hnb0,
       by show nb0.statements[fr0.stmt + 1 + 1 + 1]? = _; rw [hfr0St]; exact hSt0 3 _ rfl, rfl⟩
      (by rw [hfS0V]; exact succ_setVal_env_self (fr := fr0_2) (by rw [succ_setVal_env_size, h01Sz]; exact hvS0NLt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, h01Sz]; exact hvS0FLt)
    let fr0_4 := (fr0_3.setVal vS0F (.int slot0)).succ
    obtain ⟨heSl, hmaSl⟩ := mapM_args_1_ds (fr := fr0_4) haSl
      (succ_setVal_env_self (fr := fr0_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, h01Sz]; exact hvS0FLt))
    subst heSl
    have hslB : (bodyOf P storedLenN).isSome = true := by
      unfold storedLenOk at hslOk
      obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.mp hslOk
      obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨_, hb, _⟩ := Option.bind_eq_some_iff.mp h2
      simp [hb]
    have hslRes := storedLen_sound (regionLen := regionLen) (creations := creations) (I := I)
      (rest := { fr0_4 with work := [], pending := some ⟨.define vOlN, #[]⟩ } :: rest)
      hslOk hrelS2 hslot0Lt (by omega) hcSlU
    cases hlenOpt : solStringStoredLen slot0 with
    | none =>
      rw [hlenOpt] at hslRes
      obtain ⟨outSl, eSl', hoSl, hExSl, hOutSl⟩ := hslRes
      subst hoSl; have hboLo := hbmLo2; subst hboLo
      have hoHalt : o = .halt outSl := by cases hresLo; rfl
      subst hoHalt
      refine ⟨fun _ _ h => (by cases h), fun out' h => ?_⟩
      cases h
      obtain ⟨mEx, sEx, wEx, hStEx, hExit⟩ := steps_call_body_exits
        ⟨hfr0B ▸ hnf, by show fr0.body.blocks[fr0.block]? = _; rw [hfr0B, hfr0Blk]; exact hnb0,
         by show nb0.statements[fr0.stmt + 1 + 1 + 1 + 1]? = _; rw [hfr0St]; exact hSt0 4 _ rfl, rfl⟩
        hmaSl hslB hExSl
      exact ⟨eSl', .inr ⟨fr0, s1, w, mEx, sEx, wEx, hEnt0,
        hN0_0.trans (.step hN0_1 (hN0_2.trans (.step hN0_3 hStEx))), hExit⟩, hOutSl⟩
    | some oldLen =>
      rw [hlenOpt] at hslRes
      obtain ⟨hoSl, holdLen255, _, _, hSlRet⟩ := hslRes
      subst hoSl
      obtain ⟨envLo2, hbvLo2, hbmLo3⟩ := hbmLo2
      have henvLo2 := bindVals_one_eq hbvLo2; subst henvLo2
      -- U: bLoadOld[2..3]: bit = slot0 & 1, eq0 = (bit == 0)
      have hbitLt : slot0 &&& 1 < 2 ^ 256 := Nat.and_lt_two_pow slot0 (by decide)
      obtain ⟨envLo3, hbvLo3, hbmLo4⟩ := hbody_step_ok_ds (vals := [.int 256 (slot0 &&& 1)]) (st1 := st2) hbmLo3 (by
        simp only [stepInst, evalOp,
          env_get_ne (nodup_ne_ds hndLoU (i := 3) (j := 2) rfl rfl (by decide)),
          Std.TreeMap.getElem?_insert_self,
          Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
          Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, ↓reduceIte]; rfl)
      have henvLo3 := bindVals_one_eq hbvLo3; subst henvLo3
      -- N: nb0[4..8]
      have hN0_4 : Steps P (specHost regionLen creations) I ⟨fr0_4 :: rest⟩ s2 w
          ⟨(fr0_4.setVal vOlN (.int oldLen)).succ :: rest⟩ s2 w :=
        steps_call_body_define
          ⟨hfr0B ▸ hnf, by show fr0.body.blocks[fr0.block]? = _; rw [hfr0B, hfr0Blk]; exact hnb0,
           by show nb0.statements[fr0.stmt + 1 + 1 + 1 + 1]? = _; rw [hfr0St]; exact hSt0 4 _ rfl, rfl⟩
          hmaSl hslB (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h01Sz]; exact hvOlNLt) rfl hSlRet
      let fr0_5_raw := (fr0_4.setVal vOlN (.int oldLen)).succ
      obtain ⟨fr0_5, hfr0_5Eq, h05F, h05B, h05Blk, h05St, h05W, h05Pend, h05Rts, h05Sz, h05Env, h05Sess, h05Bor, _⟩ :=
        frame_seal_ds (fr := fr0_5_raw) (f := gN) (b := b) (blk := 0) (st := 5) (rs := fr0_5_raw.roots) (n := b.values.size)
          hfr0F hfr0B hfr0Blk (by show fr0.stmt + 1 + 1 + 1 + 1 + 1 = 5; rw [hfr0St])
          rfl rfl rfl (by simp only [fr0_5_raw, fr0_4, fr0_3, fr0_2, fr0_1, succ_setVal_env_size, hfr0Sz])
      have h05SessEq : fr0_5.sessions = #[(vSp, suspSpan, #[])] := by rw [h05Sess]; rfl
      have h05BorEq : fr0_5.borrows = #[] := by rw [h05Bor]; rfl
      have h01_r0 : fr0_1.roots[0]? = some (some (.cell cR0 [])) :=
        succ_setVal_rootK_ds (fr := { fr0 with work := [], pending := none, sessions := #[(vSp, suspSpan, #[])] }) (hfr0B ▸ hroots0) hrt0Slot hfr0_r0
      have h01_r1 : fr0_1.roots[1]? = some (some (.cell cR1 [])) :=
        succ_setVal_rootK_ds (fr := { fr0 with work := [], pending := none, sessions := #[(vSp, suspSpan, #[])] }) (hfr0B ▸ hroots1) hrt1Slot hfr0_r1
      have h01_r2 : fr0_1.roots[2]? = some (some (.cell cR2 [])) :=
        succ_setVal_rootK_ds (fr := { fr0 with work := [], pending := none, sessions := #[(vSp, suspSpan, #[])] }) (hfr0B ▸ hroots2) hrt2Slot hfr0_r2
      have h05_r0 : fr0_5.roots[0]? = some (some (.cell cR0 [])) := by
        rw [h05Rts]; exact succ_setVal_rootK_ds (hfr0B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (hfr0B ▸ hroots0) hrt0Slot
          (succ_setVal_rootK_ds (hfr0B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (hfr0B ▸ hroots0) hrt0Slot h01_r0)))
      have h05_r1 : fr0_5.roots[1]? = some (some (.cell cR1 [])) := by
        rw [h05Rts]; exact succ_setVal_rootK_ds (hfr0B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (hfr0B ▸ hroots1) hrt1Slot
          (succ_setVal_rootK_ds (hfr0B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (hfr0B ▸ hroots1) hrt1Slot h01_r1)))
      have h05_r2 : fr0_5.roots[2]? = some (some (.cell cR2 [])) := by
        rw [h05Rts]; exact succ_setVal_rootK_ds (hfr0B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (hfr0B ▸ hroots2) hrt2Slot
          (succ_setVal_rootK_ds (hfr0B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (hfr0B ▸ hroots2) hrt2Slot h01_r2)))
      have h05_0 : fr0_5.env[0]? = some (some (.ref (.host .storage slot none))) := by
        rw [h05Env, succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 6) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 5) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 4) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 3) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 2) rfl rfl (by decide))]; exact hfr0_0
      have h05_spF : fr0_5.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
        rw [h05Env, succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 6) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 5) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 4) rfl rfl (by decide))]
        exact succ_setVal_env_self (fr := fr0_1) (by rw [h01Sz]; exact hvSpFLt)
      have h05_s0F : fr0_5.env[vS0F]? = some (some (.int slot0)) := by
        rw [h05Env, succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 5) (j := 6) rfl rfl (by decide))]
        exact succ_setVal_env_self (fr := fr0_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, h01Sz]; exact hvS0FLt)
      have h05_olN : fr0_5.env[vOlN]? = some (some (.int oldLen)) := by
        rw [h05Env]; exact succ_setVal_env_self (fr := fr0_4)
          (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h01Sz]; exact hvOlNLt)
      have hN0_5 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_5) (rest := rest) (s := s2) (w := w)
        ⟨h05B ▸ hnf, by rw [h05B, h05Blk]; exact hnb0, by rw [h05St]; exact hSt0 5 _ rfl, h05W⟩
        (by rw [hfOlV]; exact h05_olN) (by rw [h05Sz]; exact hvOlFLt)
      let fr0_6 := (fr0_5.setVal vOlF (.int oldLen)).succ
      have hN0_6 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_6) (rest := rest) (s := s2) (w := w)
        ⟨h05B ▸ hnf, by show fr0_5.body.blocks[fr0_5.block]? = _; rw [h05B, h05Blk]; exact hnb0,
         by show nb0.statements[fr0_5.stmt + 1]? = _; rw [h05St]; exact hSt0 6 _ rfl, rfl⟩
        hc10 (by decide) (by rw [succ_setVal_env_size, h05Sz]; exact hv10Lt)
      let fr0_7 := (fr0_6.setVal v1_0 (.int 1)).succ
      have hN0_7 := step_define_u256_bitAnd_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_7) (rest := rest) (s := s2) (w := w)
        ⟨h05B ▸ hnf, by show fr0_5.body.blocks[fr0_5.block]? = _; rw [h05B, h05Blk]; exact hnb0,
         by show nb0.statements[fr0_5.stmt + 1 + 1]? = _; rw [h05St]; exact hSt0 7 _ rfl, rfl⟩
        (by rw [hl01V, succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 5) (j := 8) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 5) (j := 7) rfl rfl (by decide))]; exact h05_s0F)
        (by rw [hr01V]; exact succ_setVal_env_self (fr := fr0_6) (by rw [succ_setVal_env_size, h05Sz]; exact hv10Lt))
        (by show isU256Val P fr0_5.body l0_1.value = true; rw [h05B, hl01V]; exact htuS0F)
        hslot0Lt (by decide) (by rw [succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hvBitNLt)
      let fr0_8 := (fr0_7.setVal vBitN (.int ((slot0 &&& 1 : Nat) : Int))).succ
      have hN0_8 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_8) (rest := rest) (s := s2) (w := w)
        ⟨h05B ▸ hnf, by show fr0_5.body.blocks[fr0_5.block]? = _; rw [h05B, h05Blk]; exact hnb0,
         by show nb0.statements[fr0_5.stmt + 1 + 1 + 1]? = _; rw [h05St]; exact hSt0 8 _ rfl, rfl⟩
        hc00 (by decide) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hv00Lt)
      let fr0_9 := (fr0_8.setVal v0_0 (.int 0)).succ
      have hN0_9 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_9) (rest := rest) (s := s2) (w := w)
        ⟨h05B ▸ hnf, by show fr0_5.body.blocks[fr0_5.block]? = _; rw [h05B, h05Blk]; exact hnb0,
         by show nb0.statements[fr0_5.stmt + 1 + 1 + 1 + 1]? = _; rw [h05St]; exact hSt0 9 _ rfl, rfl⟩
        (by rw [hl02V, succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 9) (j := 10) rfl rfl (by decide))]
            exact succ_setVal_env_self (fr := fr0_7) (by rw [succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hvBitNLt))
        (by rw [hr02V]; exact succ_setVal_env_self (fr := fr0_8) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hv00Lt))
        (by show isU256Val P fr0_5.body l0_2.value = true; rw [h05B, hl02V]; exact htuBitN)
        (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hvEqNLt)
      have hPre05 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨fr0_5 :: rest⟩ s2 w := by
        rw [← hfr0_5Eq]; exact hN0_0.trans (.step hN0_1 (hN0_2.trans (.step hN0_3 hN0_4)))
      have hp3Arr : nb3.params = #[pOldW] := Array.toList_inj.mp hp3L
      -- Compute oldWords (0 if old short, wordCount oldLen if old long) and reach bOldJoin / nb3!
      let oldWords : Nat := if slot0 &&& 1 = 0 then 0 else wordCount oldLen
      have hOWLt : oldWords < 2 ^ 256 := by dsimp [oldWords]; split <;> [decide; (unfold wordCount; omega)]
      have hReachNb3 :
          ∃ (envOj : HEnv) (boOj : BOut) (fr3 : Frame),
            evalOp envOj (.var vSlot) = some (.int 256 slot) ∧
            evalOp envOj (.var vSliceObj) = some (.ptr objBlk 0) ∧
            evalOp envOj (.var vOldWords) = some (.int 256 oldWords) ∧
            ExecBody S I envOj bOldJoin.body st2 boOj ∧
            (match boOj with
             | .cont env' st' =>
               (∃ d, stepTerm I env' st' bOldJoin.term = .goto d ∧ ExecBlocks S I f env' (some bidOldJoin) d st' o) ∨
               (∃ vs, stepTerm I env' st' bOldJoin.term = .ret vs ∧ o = .ret vs st') ∨
               (∃ out, stepTerm I env' st' bOldJoin.term = .halt out ∧ o = .halt out)
             | .halt out => o = .halt out) ∧
            Steps P (specHost regionLen creations) I ⟨fr0_5 :: rest⟩ s2 w ⟨fr3 :: rest⟩ s2 w ∧
            fr3.func = gN ∧ fr3.body = b ∧ fr3.block = 3 ∧ fr3.stmt = 0 ∧ fr3.work = [] ∧
            fr3.pending = none ∧ fr3.env.size = b.values.size ∧
            fr3.sessions = #[(vSp, suspSpan, #[])] ∧ fr3.borrows = #[] ∧
            fr3.roots[0]? = some (some (.cell cR0 [])) ∧
            fr3.roots[1]? = some (some (.cell cR1 [])) ∧
            fr3.roots[2]? = some (some (.cell cR2 [])) ∧
            fr3.env[0]? = some (some (.ref (.host .storage slot none))) ∧
            fr3.env[vSpF]? = some (some (.ref (.cell cSl []))) ∧
            fr3.env[pOldW]? = some (some (.int oldWords)) := by
        by_cases hbit0 : slot0 &&& 1 = 0
        · -- Old short: oldWords = 0
          have how0 : oldWords = 0 := by simp [oldWords, hbit0]
          obtain ⟨envLo4, hbvLo4, hbmLo5⟩ := hbody_step_ok_ds (vals := [.int 1 1]) (st1 := st2) hbmLo4 (by
            simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, hbit0,
              Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
              Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, beq_self_eq_true, ↓reduceIte])
          have henvLo4 := bindVals_one_eq hbvLo4; subst henvLo4
          have hboLo := hbody_nil_eq hbmLo5; subst hboLo; dsimp only at hresLo
          have hblksOs := hblocks_br_next_ds (cond := true) hbLoadOldT
            (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, ↓reduceIte]) hresLo
          simp only [↓reduceIte] at hblksOs
          obtain ⟨boOs, hbmOs, hresOs⟩ := hblocks_step_body hbOldShort hbOldShortP hblksOs
          rw [hbOldShortB] at hbmOs; have hboOs := hbody_nil_eq hbmOs; subst hboOs; dsimp only at hresOs
          have hblksOj := hblocks_jump_next_ds hbOldShortT hresOs
          obtain ⟨boOj, hbmOj, hresOj⟩ := hblocks_step_phi1_2 (val := .int 256 0) (hrun := hblksOj) hbOldJoin hbOldJoinP (by
            simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp])
          -- N: nb0 branch true -> nb1 -> goto nb3 [0]
          have hcmpT : Fe.Sem.IntTy.compare .eq ((slot0 &&& 1 : Nat) : Int) ((0 : Nat) : Int) = true := by
            simp [Fe.Sem.IntTy.compare, hbit0]
          rw [hcmpT] at hN0_9
          let fr0_10 := (fr0_9.setVal vEqN (.bool true)).succ
          have hBr1 : StepTo P (specHost regionLen creations) I ⟨fr0_10 :: rest⟩ s2 w
              ⟨{ fr0_10 with block := 1, stmt := 0, work := [] } :: rest⟩ s2 w := by
            have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
              (fr := fr0_10) (blk := nb0) (tgtBlk := nb1) (cnd := cnd0) (tT := t1_0) (tF := t2_0) (cond := true)
              (rest := rest) (s := s2) (w := w)
              (h05B ▸ hnf) (by show fr0_5.body.blocks[fr0_5.block]? = _; rw [h05B, h05Blk]; exact hnb0)
              (by show nb0.statements[fr0_5.stmt + 1 + 1 + 1 + 1 + 1]? = none; rw [h05St]; exact hSt0End) rfl htm0
              (by rw [hcnd0V]; exact succ_setVal_env_self (fr := fr0_9) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hvEqNLt))
              (by show fr0_5.body.blocks[t1_0.block]? = some nb1; rw [h05B, ht10B]; exact hnb1) hp1 ht10A
            simpa [ht10B] using h
          let fr1_0_raw : Frame := { fr0_10 with block := 1, stmt := 0, work := [] }
          obtain ⟨fr1_0, hfr1_0Eq, h10F, h10B, h10Blk, h10St, h10W, h10Pend, h10Rts, h10Sz, h10Env, h10Sess, h10Bor, _⟩ :=
            frame_seal_ds (fr := fr1_0_raw) (f := gN) (b := b) (blk := 1) (st := 0) (rs := fr1_0_raw.roots) (n := b.values.size)
              h05F h05B rfl rfl rfl h05Pend rfl
              (by simp only [fr1_0_raw, fr0_10, fr0_9, fr0_8, fr0_7, fr0_6, succ_setVal_env_size, h05Sz])
          have h10_r0 : fr1_0.roots[0]? = some (some (.cell cR0 [])) := by
            rw [h10Rts]; show fr0_10.roots[0]? = _
            exact succ_setVal_rootK_ds (h05B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h05B ▸ hroots0) hrt0Slot
              (succ_setVal_rootK_ds (h05B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h05B ▸ hroots0) hrt0Slot
                (succ_setVal_rootK_ds (h05B ▸ hroots0) hrt0Slot h05_r0))))
          have h10_r1 : fr1_0.roots[1]? = some (some (.cell cR1 [])) := by
            rw [h10Rts]; show fr0_10.roots[1]? = _
            exact succ_setVal_rootK_ds (h05B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h05B ▸ hroots1) hrt1Slot
              (succ_setVal_rootK_ds (h05B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h05B ▸ hroots1) hrt1Slot
                (succ_setVal_rootK_ds (h05B ▸ hroots1) hrt1Slot h05_r1))))
          have h10_r2 : fr1_0.roots[2]? = some (some (.cell cR2 [])) := by
            rw [h10Rts]; show fr0_10.roots[2]? = _
            exact succ_setVal_rootK_ds (h05B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h05B ▸ hroots2) hrt2Slot
              (succ_setVal_rootK_ds (h05B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h05B ▸ hroots2) hrt2Slot
                (succ_setVal_rootK_ds (h05B ▸ hroots2) hrt2Slot h05_r2))))
          have h10_0 : fr1_0.env[0]? = some (some (.ref (.host .storage slot none))) := by
            rw [h10Env, succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 11) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 10) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 9) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 8) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 7) rfl rfl (by decide))]; exact h05_0
          have h10_spF : fr1_0.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
            rw [h10Env, succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 11) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 10) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 9) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 8) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 7) rfl rfl (by decide))]; exact h05_spF
          have hSt1 : ∀ (k : Nat) (st_k : Statement),
              ([⟨sid1_0, .define vZ0_1 (.const c0_1)⟩, ⟨sid1_1, .define vZ1_1 (.forward fZ0_1)⟩][k]? = some st_k) →
              nb1.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss1]; exact hk
          have hN1_0 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
            (fr := fr1_0) (rest := rest) (s := s2) (w := w)
            ⟨h10B ▸ hnf, by rw [h10B, h10Blk]; exact hnb1, by rw [h10St]; exact hSt1 0 _ rfl, h10W⟩
            hc01 (by decide) (by rw [h10Sz]; exact hvZ01Lt)
          let fr1_1 := (fr1_0.setVal vZ0_1 (.int 0)).succ
          have hN1_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
            (fr := fr1_1) (rest := rest) (s := s2) (w := w)
            ⟨h10B ▸ hnf, by show fr1_0.body.blocks[fr1_0.block]? = _; rw [h10B, h10Blk]; exact hnb1,
             by show nb1.statements[fr1_0.stmt + 1]? = _; rw [h10St]; exact hSt1 1 _ rfl, rfl⟩
            (by rw [hfZ01V]; exact succ_setVal_env_self (fr := fr1_0) (by rw [h10Sz]; exact hvZ01Lt))
            (by rw [succ_setVal_env_size, h10Sz]; exact hvZ11Lt)
          let fr1_2 := (fr1_1.setVal vZ1_1 (.int 0)).succ
          obtain ⟨arg1, harg1Arr, harg1V⟩ : ∃ op, t3_1.args = #[op] ∧ op.value = vZ1_1 := by
            unfold argVals at ht31A
            cases h : t3_1.args.toList with
            | nil => simp [h] at ht31A
            | cons op tl => cases tl with | cons _ _ => simp [h] at ht31A | nil =>
              simp [h] at ht31A; exact ⟨op, Array.toList_inj.mp h, ht31A⟩
          have h12Sz : fr1_2.env.size = b.values.size := by simp only [fr1_2, fr1_1, succ_setVal_env_size, h10Sz]
          have hG3 := step_goto_one_ds (P := P) (host := specHost regionLen creations) (I := I)
            (fr := fr1_2) (blk := nb1) (tgtBlk := nb3) (tgt := t3_1) (p0 := pOldW) (argOp := arg1) (val := .int 0)
            (rest := rest) (s := s2) (w := w)
            (h10B ▸ hnf) (by show fr1_0.body.blocks[fr1_0.block]? = _; rw [h10B, h10Blk]; exact hnb1)
            (by show nb1.statements[fr1_0.stmt + 1 + 1]? = none; rw [h10St, ← Array.getElem?_toList, hss1]; rfl)
            rfl htm1 (by show fr1_0.body.blocks[t3_1.block]? = some nb3; rw [h10B, ht31B]; exact hnb3) hp3Arr harg1Arr
            (by rw [harg1V]; exact succ_setVal_env_self (fr := fr1_1) (by rw [succ_setVal_env_size, h10Sz]; exact hvZ11Lt))
            (by rw [h12Sz]; exact hpOldWLt)
          let fr3 : Frame := { fr1_2.setVal pOldW (.int 0) with block := t3_1.block, stmt := 0, work := [] }
          have hSteps3 : Steps P (specHost regionLen creations) I ⟨fr0_5 :: rest⟩ s2 w ⟨fr3 :: rest⟩ s2 w := by
            have hA : Steps P (specHost regionLen creations) I ⟨fr0_5 :: rest⟩ s2 w ⟨fr1_0 :: rest⟩ s2 w := by
              rw [← hfr1_0Eq]; exact .step hN0_5 (.step hN0_6 (.step hN0_7 (.step hN0_8 (.step hN0_9 (.single hBr1)))))
            exact hA.trans (.step hN1_0 (.step hN1_1 (.single hG3)))
          have h3Env : fr3.env = (fr1_2.setVal pOldW (.int 0)).env := rfl
          refine ⟨((((envLo0.insert vOld0 (.int 256 slot0)).insert vOldLen (.int 256 oldLen)).insert vBitLo (.int 256 (slot0 &&& 1))).insert vEq0Lo (.int 1 1)).insert vOldWords (.int 256 0),
            boOj, fr3,
            by simp only [evalOp,
                 env_get_ne (nodup_ne_ds hndOjU (i := 2) (j := 0) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 5) (j := 0) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 4) (j := 0) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 3) (j := 0) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 2) (j := 0) rfl rfl (by decide))]; exact hLo0_slot,
            by simp only [evalOp,
                 env_get_ne (nodup_ne_ds hndOjU (i := 2) (j := 1) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 5) (j := 1) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 4) (j := 1) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 3) (j := 1) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 2) (j := 1) rfl rfl (by decide))]; exact hLo0_obj,
            by rw [how0]; simp only [evalOp, Std.TreeMap.getElem?_insert_self],
            hbmOj, hresOj, hSteps3, h10F, h10B, ht31B, rfl, rfl, h10Pend,
            by rw [h3Env, setVal_env_size, h12Sz],
            by rw [show fr3.sessions = fr1_0.sessions from rfl, h10Sess]; exact h05SessEq,
            by rw [show fr3.borrows = fr1_0.borrows from rfl, h10Bor]; exact h05BorEq,
            by show (fr1_2.setVal pOldW (.int 0)).roots[0]? = _; exact setVal_rootK_ds (h10B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h10B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h10B ▸ hroots0) hrt0Slot h10_r0)),
            by show (fr1_2.setVal pOldW (.int 0)).roots[1]? = _; exact setVal_rootK_ds (h10B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h10B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h10B ▸ hroots1) hrt1Slot h10_r1)),
            by show (fr1_2.setVal pOldW (.int 0)).roots[2]? = _; exact setVal_rootK_ds (h10B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h10B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h10B ▸ hroots2) hrt2Slot h10_r2)),
            by rw [h3Env, setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 3) rfl rfl (by decide)),
                succ_setVal_env_ne (nodup_ne_ds hnd1N (i := 0) (j := 4) rfl rfl (by decide)),
                succ_setVal_env_ne (nodup_ne_ds hnd1N (i := 0) (j := 3) rfl rfl (by decide))]; exact h10_0,
            by rw [h3Env, setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 3) rfl rfl (by decide)),
                succ_setVal_env_ne (nodup_ne_ds hnd1N (i := 2) (j := 4) rfl rfl (by decide)),
                succ_setVal_env_ne (nodup_ne_ds hnd1N (i := 2) (j := 3) rfl rfl (by decide))]; exact h10_spF,
            by rw [how0, h3Env]; exact setVal_env_self (by rw [h12Sz]; exact hpOldWLt)⟩
        · -- Old long: oldWords = wordCount oldLen
          have howL : oldWords = wordCount oldLen := by dsimp [oldWords]; exact ite_eq_right_iff.mpr (fun h => absurd h hbit0)
          obtain ⟨envLo4, hbvLo4, hbmLo5⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st2) hbmLo4 (by
            simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self,
              Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
              Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, beq_eq_false_iff_ne.mpr hbit0]; rfl)
          have henvLo4 := bindVals_one_eq hbvLo4; subst henvLo4
          have hboLo := hbody_nil_eq hbmLo5; subst hboLo; dsimp only at hresLo
          have hblksOl := hblocks_br_next_ds (cond := false) hbLoadOldT
            (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hresLo
          simp only [Bool.false_eq_true, ↓reduceIte] at hblksOl
          obtain ⟨boOl, hbmOl, hresOl⟩ := hblocks_step_body hbOldLong hbOldLongP hblksOl
          rw [hbOldLongB] at hbmOl
          obtain ⟨oWc, hcWc, hbmOl1⟩ := hbody_call_out_ds (vs := [.int 256 oldLen]) hbmOl (by
            simp only [List.mapM_cons, List.mapM_nil, evalOp,
              env_get_ne (nodup_ne_ds hndLoU (i := 5) (j := 3) rfl rfl (by decide)),
              env_get_ne (nodup_ne_ds hndLoU (i := 4) (j := 3) rfl rfl (by decide)),
              Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
          have ⟨hoWc, _, _⟩ := wordCount_sound (regionLen := regionLen) (creations := creations) (I := I)
            (s := s2) (w := w) (rest := []) hwcOk (by omega) hcWc
          subst hoWc
          obtain ⟨envOl1, hbvOl1, hbmOl2⟩ := hbmOl1
          have henvOl1 := bindVals_one_eq hbvOl1; subst henvOl1
          have hboOl := hbody_nil_eq hbmOl2; subst hboOl; dsimp only at hresOl
          have hblksOj := hblocks_jump_next_ds hbOldLongT hresOl
          obtain ⟨boOj, hbmOj, hresOj⟩ := hblocks_step_phi1_2 (val := .int 256 (wordCount oldLen)) (hrun := hblksOj) hbOldJoin hbOldJoinP (by
            simp only [beq_eq_false_iff_ne.mpr hbidOldSLNe.symm, beq_self_eq_true, Bool.false_eq_true,
              ↓reduceIte, Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self])
          -- N: nb0 branch false -> nb2 -> wordCount oldLen -> goto nb3 [oldWords]
          have hcmpF : Fe.Sem.IntTy.compare .eq ((slot0 &&& 1 : Nat) : Int) ((0 : Nat) : Int) = false := by
            unfold Fe.Sem.IntTy.compare; exact beq_eq_false_iff_ne.mpr (by exact_mod_cast hbit0)
          rw [hcmpF] at hN0_9
          let fr0_10 := (fr0_9.setVal vEqN (.bool false)).succ
          have hBr2 : StepTo P (specHost regionLen creations) I ⟨fr0_10 :: rest⟩ s2 w
              ⟨{ fr0_10 with block := 2, stmt := 0, work := [] } :: rest⟩ s2 w := by
            have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
              (fr := fr0_10) (blk := nb0) (tgtBlk := nb2) (cnd := cnd0) (tT := t1_0) (tF := t2_0) (cond := false)
              (rest := rest) (s := s2) (w := w)
              (h05B ▸ hnf) (by show fr0_5.body.blocks[fr0_5.block]? = _; rw [h05B, h05Blk]; exact hnb0)
              (by show nb0.statements[fr0_5.stmt + 1 + 1 + 1 + 1 + 1]? = none; rw [h05St]; exact hSt0End) rfl htm0
              (by rw [hcnd0V]; exact succ_setVal_env_self (fr := fr0_9) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hvEqNLt))
              (by show fr0_5.body.blocks[t2_0.block]? = some nb2; rw [h05B, ht20B]; exact hnb2) hp2 ht20A
            simpa [ht20B] using h
          let fr2_0_raw : Frame := { fr0_10 with block := 2, stmt := 0, work := [] }
          obtain ⟨fr2_0, hfr2_0Eq, h20F, h20B, h20Blk, h20St, h20W, h20Pend, h20Rts, h20Sz, h20Env, h20Sess, h20Bor, _⟩ :=
            frame_seal_ds (fr := fr2_0_raw) (f := gN) (b := b) (blk := 2) (st := 0) (rs := fr2_0_raw.roots) (n := b.values.size)
              h05F h05B rfl rfl rfl h05Pend rfl
              (by simp only [fr2_0_raw, fr0_10, fr0_9, fr0_8, fr0_7, fr0_6, succ_setVal_env_size, h05Sz])
          have h20_r0 : fr2_0.roots[0]? = some (some (.cell cR0 [])) := by
            rw [h20Rts]; show fr0_10.roots[0]? = _
            exact succ_setVal_rootK_ds (h05B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h05B ▸ hroots0) hrt0Slot
              (succ_setVal_rootK_ds (h05B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h05B ▸ hroots0) hrt0Slot
                (succ_setVal_rootK_ds (h05B ▸ hroots0) hrt0Slot h05_r0))))
          have h20_r1 : fr2_0.roots[1]? = some (some (.cell cR1 [])) := by
            rw [h20Rts]; show fr0_10.roots[1]? = _
            exact succ_setVal_rootK_ds (h05B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h05B ▸ hroots1) hrt1Slot
              (succ_setVal_rootK_ds (h05B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h05B ▸ hroots1) hrt1Slot
                (succ_setVal_rootK_ds (h05B ▸ hroots1) hrt1Slot h05_r1))))
          have h20_r2 : fr2_0.roots[2]? = some (some (.cell cR2 [])) := by
            rw [h20Rts]; show fr0_10.roots[2]? = _
            exact succ_setVal_rootK_ds (h05B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h05B ▸ hroots2) hrt2Slot
              (succ_setVal_rootK_ds (h05B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h05B ▸ hroots2) hrt2Slot
                (succ_setVal_rootK_ds (h05B ▸ hroots2) hrt2Slot h05_r2))))
          have h20_0 : fr2_0.env[0]? = some (some (.ref (.host .storage slot none))) := by
            rw [h20Env, succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 11) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 10) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 9) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 8) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 0) (j := 7) rfl rfl (by decide))]; exact h05_0
          have h20_spF : fr2_0.env[vSpF]? = some (some (.ref (.cell cSl []))) := by
            rw [h20Env, succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 11) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 10) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 9) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 8) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 3) (j := 7) rfl rfl (by decide))]; exact h05_spF
          have h20_olF : fr2_0.env[vOlF]? = some (some (.int oldLen)) := by
            rw [h20Env, succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 7) (j := 11) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 7) (j := 10) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 7) (j := 9) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne_ds hnd0N (i := 7) (j := 8) rfl rfl (by decide))]
            exact succ_setVal_env_self (fr := fr0_5) (by rw [h05Sz]; exact hvOlFLt)
          have hSt2 : ∀ (k : Nat) (st_k : Statement),
              ([⟨sid2_0, .define vW0_2 (.call csW2 wcN aW2 eW2)⟩, ⟨sid2_1, .define vW1_2 (.forward fW0_2)⟩][k]? = some st_k) →
              nb2.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss2]; exact hk
          obtain ⟨heW2, hmaW2⟩ := mapM_args_1_ds (fr := fr2_0) haW2 h20_olF
          subst heW2
          have hwcBody : (bodyOf P wcN).isSome = true := by
            cases h : bodyOf P wcN with | none => unfold wordCountOk at hwcOk; simp [h] at hwcOk | some _ => rfl
          have hWcRet := (wordCount_sound (regionLen := regionLen) (creations := creations) (I := I)
            (s := s2) (w := w) (rest := { fr2_0 with work := [], pending := some ⟨.define vW0_2, #[]⟩ } :: rest)
            hwcOk (by omega) hcWc).2.2
          have hN2_0 : Steps P (specHost regionLen creations) I ⟨fr2_0 :: rest⟩ s2 w
              ⟨(fr2_0.setVal vW0_2 (.int (wordCount oldLen))).succ :: rest⟩ s2 w :=
            steps_call_body_define
              ⟨h20B ▸ hnf, by rw [h20B, h20Blk]; exact hnb2, by rw [h20St]; exact hSt2 0 _ rfl, h20W⟩
              hmaW2 hwcBody (by rw [h20Sz]; exact hvW02Lt) h20Pend hWcRet
          let fr2_1 := (fr2_0.setVal vW0_2 (.int (wordCount oldLen))).succ
          have hN2_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
            (fr := fr2_1) (rest := rest) (s := s2) (w := w)
            ⟨h20B ▸ hnf, by show fr2_0.body.blocks[fr2_0.block]? = _; rw [h20B, h20Blk]; exact hnb2,
             by show nb2.statements[fr2_0.stmt + 1]? = _; rw [h20St]; exact hSt2 1 _ rfl, rfl⟩
            (by rw [hfW02V]; exact succ_setVal_env_self (fr := fr2_0) (by rw [h20Sz]; exact hvW02Lt))
            (by rw [succ_setVal_env_size, h20Sz]; exact hvW12Lt)
          let fr2_2 := (fr2_1.setVal vW1_2 (.int (wordCount oldLen))).succ
          obtain ⟨arg2, harg2Arr, harg2V⟩ : ∃ op, t3_2.args = #[op] ∧ op.value = vW1_2 := by
            unfold argVals at ht32A
            cases h : t3_2.args.toList with
            | nil => simp [h] at ht32A
            | cons op tl => cases tl with | cons _ _ => simp [h] at ht32A | nil =>
              simp [h] at ht32A; exact ⟨op, Array.toList_inj.mp h, ht32A⟩
          have h22Sz : fr2_2.env.size = b.values.size := by simp only [fr2_2, fr2_1, succ_setVal_env_size, h20Sz]
          have hG3 := step_goto_one_ds (P := P) (host := specHost regionLen creations) (I := I)
            (fr := fr2_2) (blk := nb2) (tgtBlk := nb3) (tgt := t3_2) (p0 := pOldW) (argOp := arg2) (val := .int (wordCount oldLen))
            (rest := rest) (s := s2) (w := w)
            (h20B ▸ hnf) (by show fr2_0.body.blocks[fr2_0.block]? = _; rw [h20B, h20Blk]; exact hnb2)
            (by show nb2.statements[fr2_0.stmt + 1 + 1]? = none; rw [h20St, ← Array.getElem?_toList, hss2]; rfl)
            rfl htm2 (by show fr2_0.body.blocks[t3_2.block]? = some nb3; rw [h20B, ht32B]; exact hnb3) hp3Arr harg2Arr
            (by rw [harg2V]; exact succ_setVal_env_self (fr := fr2_1) (by rw [succ_setVal_env_size, h20Sz]; exact hvW12Lt))
            (by rw [h22Sz]; exact hpOldWLt)
          let fr3 : Frame := { fr2_2.setVal pOldW (.int (wordCount oldLen)) with block := t3_2.block, stmt := 0, work := [] }
          have hSteps3 : Steps P (specHost regionLen creations) I ⟨fr0_5 :: rest⟩ s2 w ⟨fr3 :: rest⟩ s2 w := by
            have hA : Steps P (specHost regionLen creations) I ⟨fr0_5 :: rest⟩ s2 w ⟨fr2_0 :: rest⟩ s2 w := by
              rw [← hfr2_0Eq]; exact .step hN0_5 (.step hN0_6 (.step hN0_7 (.step hN0_8 (.step hN0_9 (.single hBr2)))))
            exact hA.trans (hN2_0.trans (.step hN2_1 (.single hG3)))
          have h3Env : fr3.env = (fr2_2.setVal pOldW (.int (wordCount oldLen))).env := rfl
          refine ⟨(((((envLo0.insert vOld0 (.int 256 slot0)).insert vOldLen (.int 256 oldLen)).insert vBitLo (.int 256 (slot0 &&& 1))).insert vEq0Lo (.int 1 0)).insert vOldWc (.int 256 (wordCount oldLen))).insert vOldWords (.int 256 (wordCount oldLen)),
            boOj, fr3,
            by simp only [evalOp,
                 env_get_ne (nodup_ne_ds hndOjU (i := 2) (j := 0) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndOlU (i := 2) (j := 0) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 5) (j := 0) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 4) (j := 0) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 3) (j := 0) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 2) (j := 0) rfl rfl (by decide))]; exact hLo0_slot,
            by simp only [evalOp,
                 env_get_ne (nodup_ne_ds hndOjU (i := 2) (j := 1) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndOlU (i := 2) (j := 1) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 5) (j := 1) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 4) (j := 1) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 3) (j := 1) rfl rfl (by decide)),
                 env_get_ne (nodup_ne_ds hndLoU (i := 2) (j := 1) rfl rfl (by decide))]; exact hLo0_obj,
            by rw [howL]; simp only [evalOp, Std.TreeMap.getElem?_insert_self],
            hbmOj, hresOj, hSteps3, h20F, h20B, ht32B, rfl, rfl, h20Pend,
            by rw [h3Env, setVal_env_size, h22Sz],
            by rw [show fr3.sessions = fr2_0.sessions from rfl, h20Sess]; exact h05SessEq,
            by rw [show fr3.borrows = fr2_0.borrows from rfl, h20Bor]; exact h05BorEq,
            by show (fr2_2.setVal pOldW (.int (wordCount oldLen))).roots[0]? = _; exact setVal_rootK_ds (h20B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h20B ▸ hroots0) hrt0Slot (succ_setVal_rootK_ds (h20B ▸ hroots0) hrt0Slot h20_r0)),
            by show (fr2_2.setVal pOldW (.int (wordCount oldLen))).roots[1]? = _; exact setVal_rootK_ds (h20B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h20B ▸ hroots1) hrt1Slot (succ_setVal_rootK_ds (h20B ▸ hroots1) hrt1Slot h20_r1)),
            by show (fr2_2.setVal pOldW (.int (wordCount oldLen))).roots[2]? = _; exact setVal_rootK_ds (h20B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h20B ▸ hroots2) hrt2Slot (succ_setVal_rootK_ds (h20B ▸ hroots2) hrt2Slot h20_r2)),
            by rw [h3Env, setVal_env_ne (nodup_ne_ds hnd3N (i := 0) (j := 3) rfl rfl (by decide)),
                succ_setVal_env_ne (nodup_ne_ds hnd2N (i := 0) (j := 5) rfl rfl (by decide)),
                succ_setVal_env_ne (nodup_ne_ds hnd2N (i := 0) (j := 4) rfl rfl (by decide))]; exact h20_0,
            by rw [h3Env, setVal_env_ne (nodup_ne_ds hnd3N (i := 2) (j := 3) rfl rfl (by decide)),
                succ_setVal_env_ne (nodup_ne_ds hnd2N (i := 2) (j := 5) rfl rfl (by decide)),
                succ_setVal_env_ne (nodup_ne_ds hnd2N (i := 2) (j := 4) rfl rfl (by decide))]; exact h20_spF,
            by rw [howL, h3Env]; exact setVal_env_self (by rw [h22Sz]; exact hpOldWLt)⟩
      obtain ⟨envOj, boOj, fr3, hEvOjSlot, hEvOjObj, hEvOjOW, hbmOj, hresOj, hStepsTo3,
        h3F, h3B, h3Blk, h3St, h3W, h3Pend, h3Sz, h3Sess, h3Bor, h3R0, h3R1, h3R2, h3_0, h3_spF, h3_pOW⟩ := hReachNb3
      have hBrRes := dynStringStore_branches (rest := rest) (s0 := s) (n0 := s.cells.size) (baseOff := off + 32)
        (_bidOldShort := bidOldShort) (_bidOldLong := bidOldLong)
        info hslot hOWLt he hfitPayload hwrPayload hbaseOffLt (by rw [← hencEq]; exact henc256) hbud
        hroots0 hrt0Slot hroots1 hrt1Slot hroots2 hrt2Slot hentFind hspE hcod hpinE
        (Nat.le_refl _) (by dsimp [cR1]; omega) (by dsimp [cR2]; omega)
        (by dsimp [cR0, cR1]; omega) (by dsimp [cR2, cR1]; omega) (by dsimp [cSl, cR0]; omega) (by dsimp [cSl, cR1]; omega)
        hobjN0 hcapSpF hnf
        hbOldJoinB hbOldJoinT hndOjU hbNewShort hbNewShortP hbNewShortB hbNewShortT hndNsU hskipShort
        hbShortStore hbShortStoreP hbShortStoreB hbShortStoreT hndSsU
        hbNewLong hbNewLongP hbNewLongB hbNewLongT hndNlU
        hbLongLoop hbLongLoopP hbLongLoopB hbLongLoopT hbidLlNe hndLlU
        hbLongBody hbLongBodyP hbLongBodyB hbLongBodyT hndLbU hskipLong
        hbTailJoin hbTJP hbTJB hbTJT hprevSLNe hndTJ
        hbClearLoop hbClearLoopP hbClearLoopB hbClearLoopT hbidClNe hndClU
        hbClearBody hbClearBodyP hbClearBodyB hbClearBodyT hndCbU
        hbClearDone hbClearDoneP hbClearDoneB hbClearDoneT
        hnb3 hnb4 hnb5 hnb6 hnb7 hnb8 hnb9 hnb10 hnb11 hnb12
        hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12
        hss3 htm3 hvOldWLt hvMS3Lt hvLenU3Lt hvLen256Lt hvNewLenLt hvZ03Lt hvZ13Lt hv323Lt hvLt3Lt hnd3N
        htuLenU3 htoTy3 htuNewLen hfOld3V ⟨pb_beq_cap_ds hplSp3B, hplSp3P⟩ haL3 hsc3V hfL256V hc03 hfZ03V
        ⟨pb_beq_root_ds hplR03B, hplR03P⟩ hsvZ3V hc323 hl31V hr31V hcnd3V ht43B ht43A ht53B ht53A
        hss4 htm4 hv04Lt hvMS4Lt hvPw4Lt hv24Lt hvMul4Lt hvOr4Lt hvU04Lt hvU14Lt hnd4N htuPw4
        hc04 ⟨pb_beq_cap_ds hplSp4B, hplSp4P⟩ haP4 hc24 hl41V hr41V hl42V hr42V
        (pb_beq_cap_ds hplS04B) (path_beq_f00_ds hplS04P) hplS04Ty hsvOr4V hcu04 hfu04V ht64B ht64A
        hss5 htm5 hv25Lt hvMul5Lt hv15Lt hvHdr5Lt hvU05Lt hvNw5Lt hvNwF5Lt hvU15Lt hv05Lt hv0F5Lt hnd5N htuMul5
        hc25 hl51V hr51V hc15 hl52V hr52V (pb_beq_cap_ds hplS05B) (path_beq_f00_ds hplS05P) hplS05Ty hsvHdr5V
        hcu05 haW5 hfNw5V ⟨pb_beq_root_ds hplR05B, hplR05P⟩ hsvNw5V hcu15 hc05 hf05V ⟨pb_beq_root_ds hplR15B, hplR15P⟩ hsv05V ht75B ht75A
        hss6 htm6 hvSc6Lt hvScF6Lt hnd6N ⟨pb_beq_root_ds hplR06B, hplR06P⟩ hfSc6V ⟨pb_beq_root_ds hplR26B, hplR26P⟩ hsvSc6V ht106B ht106A
        hss7 htm7 hvI7Lt hvIF7Lt hvNw7Lt hvLt7Lt hnd7N htuIF7 ⟨pb_beq_root_ds hplR17B, hplR17P⟩ hfI7V ⟨pb_beq_root_ds hplR07B, hplR07P⟩ hl7V hr7V hcnd7V ht8B ht8A ht9B ht9A
        hss8 htm8 hvI08Lt hvIF08Lt hv328Lt hvOff8Lt hvMS8Lt hvPw8Lt hvKey8Lt hvU08Lt hv18Lt hvI18Lt hvNxt8Lt hvNxtF8Lt hvU18Lt
        hnd8N htuIF08 htuI18 ⟨pb_beq_root_ds hplR1a8B, hplR1a8P⟩ hfI08V hc328 hl81V hr81V ⟨pb_beq_cap_ds hplSp8B, hplSp8P⟩ haPw8
        ⟨pb_beq_root_ds hplR1b8B, hplR1b8P⟩ (pb_beq_cap_ds hplEnt8B) (path_beq_f0e_ds hplEnt8P) hplEnt8Ty hsvPw8V hcu08 hc18
        ⟨pb_beq_root_ds hplR1c8B, hplR1c8P⟩ hl82V hr82V hfNxt8V ⟨pb_beq_root_ds hplR1d8B, hplR1d8P⟩ hsvNxt8V hcu18 ht78B ht78A
        hss9 htm9 hvU09Lt hvU19Lt hnd9N hcu09 hfu09V ht69B ht69A
        hss10 htm10 hvI10Lt hvIF10Lt hvLt10Lt hnd10N htuIF10 ⟨pb_beq_root_ds hplR210B, hplR210P⟩ hfI10V hl10V hr10V hcnd10V ht11B ht11A ht12B ht12A
        hss11 htm11 hv011Lt hvKey11Lt hvU011Lt hv111Lt hvI111Lt hvNxt11Lt hvNxtF11Lt hvU111Lt hnd11N htuI111 hc011
        ⟨pb_beq_root_ds hplR2a11B, hplR2a11P⟩ (pb_beq_cap_ds hplEnt11B) (path_beq_f0e_ds hplEnt11P) hplEnt11Ty hsv011V
        hcu011 hc111 ⟨pb_beq_root_ds hplR2b11B, hplR2b11P⟩ hl11V hr11V hfNxt11V ⟨pb_beq_root_ds hplR2c11B, hplR2c11P⟩ hsvNxt11V hcu111 ht1011B ht1011A
        hss12 htm12 hvU012Lt hcu012
        hlenOk hpwOk hwcOk hlocOk hslideSpan
        hrelS2 hckS2 hobj2 hwrObj0 hwrObj1 hldObj0 hldObj1 hcR0Lt2 hcR1Lt2 hcR2Lt2 hcSlLt2 hcSl2
        hEvOjSlot hEvOjObj hEvOjOW hresOj hbmOj
        h3F h3B h3Blk h3St h3W h3Pend h3Sz h3Sess h3Bor h3R0 h3R1 h3R2 h3_0 h3_spF h3_pOW
      refine ⟨fun vals hs' ho => ?_, fun out ho => ?_⟩
      · obtain ⟨s', w', frRet, hck', hStepsFin, hRet, hvals, hrel'⟩ := hBrRes.1 vals hs' ho
        exact ⟨s', w', hck', ⟨fr0, s1, w, frRet, hEnt0, hPre05.trans (hStepsTo3.trans hStepsFin), hRet⟩, hvals, hrel'⟩
      · obtain ⟨m, s', w', e', hStepsEx, hExM, hm⟩ := hBrRes.2 out ho
        exact ⟨e', .inr ⟨fr0, s1, w, m, s', w', hEnt0, hPre05.trans (hStepsTo3.trans hStepsEx), hExM⟩, hm⟩

theorem dynStringStore_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU revU : String} {gN revN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {slot : Nat} {arg1 : Value}
    {e : HeapEntry} {off len encSize : Nat}
    {effects : Array (Nat × Ref)} {rest : List Frame}
    (hok : dynStringStoreOk P S.module gU gN = some (revU, revN))
    (hrel : StRel G s w st)
    (he : e ∈ G.heap)
    (harg1 : (∃ cStr path xStr, arg1 = .ref (.cell cStr path) ∧ s.cells[cStr]? = some (some xStr) ∧
        xStr.get path = .ok (.agg #[.ptr (e.addr + off), .int len, .int encSize])) ∨
      arg1 = .agg #[.ptr (e.addr + off), .int len, .int encSize])
    (hencEq : encSize = 32 + ((len + 31) / 32) * 32)
    (hfitEnc : off + encSize ≤ e.len) (henc256 : encSize < 2 ^ 256)
    (hwrEnc : ∀ i < encSize, Written G e.block (off + i))
    (hbud : G.req0 + G.spent + 64 < heapBudget)
    (hrun : ExecFunc S I gU [.int 256 slot, .agg [.ptr e.block off, .int 256 len, .int 256 encSize]] st o) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ s' w',
        CellsKeep s.cells.size s s' G G ∧
        ReturnsTo P (specHost regionLen creations) I gN
          #[.ref (.host .storage slot none), arg1] effects rest s w unitValue s' w' ∧
        vals = [] ∧ StRel G s' w' hs') ∧
    (∀ out, o = .halt out →
      ∃ e', ExitsWith P (specHost regionLen creations) I gN
          #[.ref (.host .storage slot none), arg1] effects rest s w e' ∧
        OutMatches out e') := by
  unfold dynStringStoreOk at hok
  obtain ⟨f, huf, hok1⟩ := Option.bind_eq_some_iff.mp hok; clear hok
  obtain ⟨b, hbn, hok2⟩ := Option.bind_eq_some_iff.mp hok1; clear hok1
  obtain ⟨vSlot, vStr, strTy, hfParams, hok3a⟩ := match_params_store_ds hok2; clear hok2
  obtain ⟨hstrOk, hok3b⟩ := guard_jp_ds hok3a; clear hok3a
  simp only [Bool.and_eq_true, bne_iff_ne] at hstrOk
  obtain ⟨_, _⟩ := hstrOk
  obtain ⟨hcfg, hok3c⟩ := guard_jp_ds hok3b; clear hok3b
  simp only [Bool.and_eq_true, beq_iff_eq] at hcfg
  obtain ⟨⟨⟨hbEnt, hbPC⟩, _⟩, hbNoFl⟩ := hcfg
  -- b0: objAlloc sliceTy
  obtain ⟨b0, hb0Head, hok4a⟩ := Option.bind_eq_some_iff.mp hok3c; clear hok3c
  obtain ⟨hb0P, hok4b⟩ := guard_jp_ds hok4a; clear hok4a; rw [List.isEmpty_iff] at hb0P
  obtain ⟨⟨vSliceObj_0, bid1_0⟩, hb0M, hok5⟩ := Option.bind_eq_some_iff.mp hok4b; clear hok4b
  split at hb0M; swap; · cases hb0M
  rename_i vSliceObj sliceTy sliceTy' bid1 hb0B hb0T
  obtain ⟨hb0C, hb0MEq⟩ := ite_some_none_eq_some hb0M; clear hb0M
  simp only [Prod.mk.injEq] at hb0MEq; obtain ⟨rfl, rfl⟩ := hb0MEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb0C
  obtain ⟨⟨hslicePair, hsliceEq⟩, hnd0U⟩ := hb0C; rw [hsliceEq] at hb0B; clear hsliceEq
  -- b1: jump bidSpan
  obtain ⟨b1, hb1, hok5a⟩ := Option.bind_eq_some_iff.mp hok5; clear hok5
  obtain ⟨hb1P, hok5b⟩ := guard_jp_ds hok5a; clear hok5a; rw [List.isEmpty_iff] at hb1P
  obtain ⟨bidSpan_0, hb1M, hok6⟩ := Option.bind_eq_some_iff.mp hok5b; clear hok5b
  split at hb1M; swap; · cases hb1M
  rename_i bidSpan hb1B hb1T
  simp only [Option.some.injEq] at hb1M; subst bidSpan_0
  -- bSpan
  obtain ⟨bSpan, hbSpan, hok6a⟩ := Option.bind_eq_some_iff.mp hok6; clear hok6
  obtain ⟨hbSpanP, hok6b⟩ := guard_jp_ds hok6a; clear hok6a; rw [List.isEmpty_iff] at hbSpanP
  obtain ⟨⟨vDataPtr_0, vStrLen_0, bidSpanStore_0⟩, hbSpM, hok7⟩ := Option.bind_eq_some_iff.mp hok6b; clear hok6b
  split at hbSpM; swap; · cases hbSpM
  rename_i vPtrSp aStr0 vDataPtr aPtrSp vStrLen aStr1 bidSpanStore hbSpanB hbSpanT
  obtain ⟨hbSpC, hbSpMEq⟩ := ite_some_none_eq_some hbSpM; clear hbSpM
  simp only [Prod.mk.injEq] at hbSpMEq; obtain ⟨rfl, rfl, rfl⟩ := hbSpMEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbSpC
  obtain ⟨⟨⟨haStr0, haPtrSp⟩, haStr1⟩, hndSpanU⟩ := hbSpC
  rw [haStr0, haPtrSp, haStr1] at hbSpanB; clear haStr0 haPtrSp haStr1
  -- bSpanStore
  obtain ⟨bSpanStore, hbSpanStore, hok7a⟩ := Option.bind_eq_some_iff.mp hok7; clear hok7
  obtain ⟨hbSpanStoreP, hok7b⟩ := guard_jp_ds hok7a; clear hok7a; rw [List.isEmpty_iff] at hbSpanStoreP
  obtain ⟨bidAfterSpan_0, hbStM, hok8⟩ := Option.bind_eq_some_iff.mp hok7b; clear hok7b
  split at hbStM; swap; · cases hbStM
  rename_i vSlAgg slTy slTy' aDP aLen slTy'' aObjSt aSlAgg bidAfterSpan hbSpanStoreB hbSpanStoreT
  obtain ⟨hbStC, hbStMEq⟩ := ite_some_none_eq_some hbStM; clear hbStM
  subst hbStMEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hbStC
  obtain ⟨hslPair, hslEq1, hslEq2, haDP, haLen, haObjSt, haSlAgg, hndStU⟩ := hbStC
  rw [hslEq1, hslEq2, haDP, haLen, haObjSt, haSlAgg] at hbSpanStoreB; clear hslEq1 hslEq2 haDP haLen haObjSt haSlAgg
  -- bAfterSpan
  obtain ⟨bAfterSpan, hbAfterSpan, hok8a⟩ := Option.bind_eq_some_iff.mp hok8; clear hok8
  obtain ⟨hbAfterSpanP, hok8b⟩ := guard_jp_ds hok8a; clear hok8a; rw [List.isEmpty_iff] at hbAfterSpanP
  obtain ⟨bidLoadOld_0, hbAsM, hok9⟩ := Option.bind_eq_some_iff.mp hok8b; clear hok8b
  split at hbAsM; swap; · cases hbAsM
  rename_i bidLoadOld hbAfterSpanB hbAfterSpanT
  simp only [Option.some.injEq] at hbAsM; subst bidLoadOld_0
  -- bLoadOld
  obtain ⟨bLoadOld, hbLoadOld, hok9a⟩ := Option.bind_eq_some_iff.mp hok9; clear hok9
  obtain ⟨hbLoadOldP, hok9b⟩ := guard_jp_ds hok9a; clear hok9a; rw [List.isEmpty_iff] at hbLoadOldP
  obtain ⟨⟨vOldLen_0, storedLenU_0, bidOldShort_0, bidOldLong_0⟩, hbLoM, hok10⟩ := Option.bind_eq_some_iff.mp hok9b; clear hok9b
  split at hbLoM; swap; · cases hbLoM
  rename_i vOld0 aSlotLo vOldLen storedLenU aOld0 vBitLo aOld0' vEq0Lo aBitLo aEq0Lo bidOldShort bidOldLong hbLoadOldB hbLoadOldT
  obtain ⟨hbLoC, hbLoMEq⟩ := ite_some_none_eq_some hbLoM; clear hbLoM
  simp only [Prod.mk.injEq] at hbLoMEq; obtain ⟨rfl, rfl, rfl, rfl⟩ := hbLoMEq
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hbLoC
  obtain ⟨haSlotLo, haOld0, haOld0', haBitLo, haEq0Lo, hbidOldSLNe, hndLoU⟩ := hbLoC
  rw [haSlotLo, haOld0, haOld0', haBitLo] at hbLoadOldB; rw [haEq0Lo] at hbLoadOldT
  clear haSlotLo haOld0 haOld0' haBitLo haEq0Lo
  -- bOldShort, bOldLong
  obtain ⟨bOldShort, hbOldShort, hok10a⟩ := Option.bind_eq_some_iff.mp hok10; clear hok10
  obtain ⟨bOldLong, hbOldLong, hok10b⟩ := Option.bind_eq_some_iff.mp hok10a; clear hok10a
  obtain ⟨hOldPhis, hok10c⟩ := guard_jp_ds hok10b; clear hok10b
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hOldPhis
  obtain ⟨hbOldShortP, hbOldLongP⟩ := hOldPhis
  obtain ⟨bidOldJoin_0, hbOsM, hok11⟩ := Option.bind_eq_some_iff.mp hok10c; clear hok10c
  split at hbOsM; swap; · cases hbOsM
  rename_i bidOldJoin hbOldShortB hbOldShortT
  simp only [Option.some.injEq] at hbOsM; subst bidOldJoin_0
  obtain ⟨⟨wcU_0, vOldWc_0⟩, hbOlM, hok12⟩ := Option.bind_eq_some_iff.mp hok11; clear hok11
  split at hbOlM; swap; · cases hbOlM
  rename_i vOldWc wcU aOL bjOl hbOldLongB hbOldLongT
  obtain ⟨hbOlC, hbOlMEq⟩ := ite_some_none_eq_some hbOlM; clear hbOlM
  simp only [Prod.mk.injEq] at hbOlMEq; obtain ⟨rfl, rfl⟩ := hbOlMEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbOlC
  obtain ⟨⟨haOL, hbjOl⟩, hndOlU⟩ := hbOlC
  rw [haOL] at hbOldLongB; rw [hbjOl] at hbOldLongT; clear haOL hbjOl
  -- bOldJoin
  obtain ⟨bOldJoin, hbOldJoin, hok12a⟩ := Option.bind_eq_some_iff.mp hok12; clear hok12
  obtain ⟨⟨vOldWords_0, lenU_0, vNewLen_0, bidNewShort_0, bidNewLong_0⟩, hbOjM, hok13⟩ := Option.bind_eq_some_iff.mp hok12a; clear hok12a
  split at hbOjM; swap; · cases hbOjM
  rename_i vOldWords p1Oj w2Oj p2Oj vNewLen lenU aObjOj vLt32 aNLOj aLt32 bidNewShort bidNewLong hbOldJoinP hbOldJoinB hbOldJoinT
  obtain ⟨hbOjC, hbOjMEq⟩ := ite_some_none_eq_some hbOjM; clear hbOjM
  simp only [Prod.mk.injEq] at hbOjMEq; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hbOjMEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hbOjC
  obtain ⟨hp1Oj, hp2Oj, hw2Oj, haObjOj, haNLOj, haLt32, hndOjU⟩ := hbOjC
  rw [hp1Oj, hp2Oj, hw2Oj] at hbOldJoinP; rw [haObjOj, haNLOj] at hbOldJoinB; rw [haLt32] at hbOldJoinT
  clear hp1Oj hp2Oj hw2Oj haObjOj haNLOj haLt32
  -- bNewShort, skipEmptyJumps, bShortStore
  obtain ⟨bNewShort, hbNewShort, hok13a⟩ := Option.bind_eq_some_iff.mp hok13; clear hok13
  obtain ⟨hbNewShortP, hok13b⟩ := guard_jp_ds hok13a; clear hok13a; rw [List.isEmpty_iff] at hbNewShortP
  obtain ⟨⟨pwU_0, vShortPw_0, bidShortMid_0⟩, hbNsM, hok14⟩ := Option.bind_eq_some_iff.mp hok13b; clear hok13b
  split at hbNsM; swap; · cases hbNsM
  rename_i vShortPw pwU aObjNs bidShortMid hbNewShortB hbNewShortT
  obtain ⟨hbNsC, hbNsMEq⟩ := ite_some_none_eq_some hbNsM; clear hbNsM
  simp only [Prod.mk.injEq] at hbNsMEq; obtain ⟨rfl, rfl, rfl⟩ := hbNsMEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbNsC
  obtain ⟨haObjNs, hndNsU⟩ := hbNsC; rw [haObjNs] at hbNewShortB; clear haObjNs
  obtain ⟨⟨prevShort, bidShortStore⟩, hskipShort, hok14a⟩ := Option.bind_eq_some_iff.mp hok14; clear hok14
  obtain ⟨bShortStore, hbShortStore, hok14b⟩ := Option.bind_eq_some_iff.mp hok14a; clear hok14a
  obtain ⟨hbShortStoreP, hok14c⟩ := guard_jp_ds hok14b; clear hok14b; rw [List.isEmpty_iff] at hbShortStoreP
  obtain ⟨bidAfterShort_0, hbSsM, hok15⟩ := Option.bind_eq_some_iff.mp hok14c; clear hok14c
  split at hbSsM; swap; · cases hbSsM
  rename_i vMul2S aNLS vWordS aPwS aMul2S aSlotS aWordS bidAfterShort hbShortStoreB hbShortStoreT
  obtain ⟨hbSsC, hbSsMEq⟩ := ite_some_none_eq_some hbSsM; clear hbSsM
  subst hbSsMEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hbSsC
  obtain ⟨haNLS, haPwS, haMul2S, haSlotS, haWordS, hndSsU⟩ := hbSsC
  rw [haNLS, haPwS, haMul2S, haSlotS, haWordS] at hbShortStoreB; clear haNLS haPwS haMul2S haSlotS haWordS
  -- bNewLong, bLongLoop, bLongBody
  obtain ⟨bNewLong, hbNewLong, hok15a⟩ := Option.bind_eq_some_iff.mp hok15; clear hok15
  obtain ⟨hbNewLongP, hok15b⟩ := guard_jp_ds hok15a; clear hok15a; rw [List.isEmpty_iff] at hbNewLongP
  obtain ⟨⟨vNewWords_0, bidLongLoop_0⟩, hbNlM, hok16⟩ := Option.bind_eq_some_iff.mp hok15b; clear hok15b
  split at hbNlM; swap; · cases hbNlM
  rename_i vMul2L aNLL vHdrL aMul2L aSlotL aHdrL vNewWords wcU' aNL2L bidLongLoop hbNewLongB hbNewLongT
  obtain ⟨hbNlC, hbNlMEq⟩ := ite_some_none_eq_some hbNlM; clear hbNlM
  simp only [Prod.mk.injEq] at hbNlMEq; obtain ⟨rfl, rfl⟩ := hbNlMEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hbNlC
  obtain ⟨haNLL, haMul2L, haSlotL, haHdrL, hwcU', haNL2L, hndNlU⟩ := hbNlC
  rw [haNLL, haMul2L, haSlotL, haHdrL, hwcU', haNL2L] at hbNewLongB; clear haNLL haMul2L haSlotL haHdrL hwcU' haNL2L
  obtain ⟨bLongLoop, hbLongLoop, hok16a⟩ := Option.bind_eq_some_iff.mp hok16; clear hok16
  obtain ⟨⟨vIdxL_0, vNextLPhi_0, bidLongBody_0, bidLongExit_0⟩, hbLlM, hok17⟩ := Option.bind_eq_some_iff.mp hok16a; clear hok16a
  split at hbLlM; swap; · cases hbLlM
  rename_i vIdxL p0Ll vNextLPhi pBackLl vCL aILl aNWLl aCLl bidLongBody bidLongExit hbLongLoopP hbLongLoopB hbLongLoopT
  obtain ⟨hbLlC, hbLlMEq⟩ := ite_some_none_eq_some hbLlM; clear hbLlM
  simp only [Prod.mk.injEq] at hbLlMEq; obtain ⟨rfl, rfl, rfl, rfl⟩ := hbLlMEq
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hbLlC
  obtain ⟨hp0Ll, hpBackLl, hbidLlNe, haILl, haNWLl, haCLl, hndLlU⟩ := hbLlC
  rw [hp0Ll, hpBackLl] at hbLongLoopP; rw [haILl, haNWLl] at hbLongLoopB; rw [haCLl] at hbLongLoopT
  clear hp0Ll hpBackLl haILl haNWLl haCLl
  obtain ⟨bLongBody, hbLongBody, hok17a⟩ := Option.bind_eq_some_iff.mp hok17; clear hok17
  obtain ⟨hbLongBodyP, hok17b⟩ := guard_jp_ds hok17a; clear hok17a; rw [List.isEmpty_iff] at hbLongBodyP
  obtain ⟨locU_0, hbLbM, hok18⟩ := Option.bind_eq_some_iff.mp hok17b; clear hok17b
  split at hbLbM; swap; · cases hbLbM
  rename_i vOffL aILb vPwL pwU' aObjLb aOffLb vLocL locTypL locU aS0Lb aS1Lb aI2Lb vSlotIL aLocLb aSlotIL aPwLb
    vNextLb aI3Lb bBackLb hbLongBodyB hbLongBodyT
  obtain ⟨hbLbC, hbLbMEq⟩ := ite_some_none_eq_some hbLbM; clear hbLbM
  subst hbLbMEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hbLbC
  obtain ⟨haILb, hpwU', haObjLb, haOffLb, haS0Lb, haS1Lb, haI2Lb, haLocLb, haSlotIL, haPwLb, haI3Lb, hbBackLb, hvNxtLb, hndLbU⟩ := hbLbC
  rw [haILb, hpwU', haObjLb, haOffLb, haS0Lb, haS1Lb, haI2Lb, haLocLb, haSlotIL, haPwLb, haI3Lb, hvNxtLb] at hbLongBodyB
  rw [hvNxtLb] at hndLbU
  rw [hbBackLb] at hbLongBodyT
  clear haILb hpwU' haObjLb haOffLb haS0Lb haS1Lb haI2Lb haLocLb haSlotIL haPwLb haI3Lb hbBackLb hvNxtLb
  -- skipEmptyJumps after long loop, bTailJoin, bClearLoop, bClearBody, bClearDone
  obtain ⟨⟨prevLongExit, bidTailJoin⟩, hskipLong, hok18a⟩ := Option.bind_eq_some_iff.mp hok18; clear hok18
  obtain ⟨hbtjEq, hok18b⟩ := guard_jp_ds hok18a; clear hok18a
  have hbidTailJoinEq : bidTailJoin = bidAfterShort := beq_iff_eq.mp hbtjEq
  subst hbidTailJoinEq; clear hbtjEq
  obtain ⟨bTailJoin, hbTailJoin, hok18c⟩ := Option.bind_eq_some_iff.mp hok18b; clear hok18b
  obtain ⟨⟨vStartClear_0, bidClearLoop_0⟩, hbTjM, hok19⟩ := Option.bind_eq_some_iff.mp hok18c; clear hok18c
  have ⟨vStartClear, bidClearLoop, hbTJP, hbTJB, hbTJT, hprevSLNe, hndTJ, hscEq, hclEq⟩ :
      ∃ vSC bCL,
        (bTailJoin.phis = [⟨vSC, .int 256, [(.imm 256 0, bidShortStore), (.var vNewWords, prevLongExit)]⟩] ∨
         bTailJoin.phis = [⟨vSC, .int 256, [(.var vNewWords, prevLongExit), (.imm 256 0, bidShortStore)]⟩]) ∧
        bTailJoin.body = [] ∧ bTailJoin.term = .base (.jump bCL) ∧
        bidShortStore ≠ prevLongExit ∧ [vSlot, vOldWords, vSC].Nodup ∧
        vSC = vStartClear_0 ∧ bCL = bidClearLoop_0 := by
    split at hbTjM
    · rename_i vSC pS vNW' pL bCL hp hb ht
      obtain ⟨hc, hEq⟩ := ite_some_none_eq_some hbTjM
      simp only [Prod.mk.injEq] at hEq
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hc
      obtain ⟨rfl, rfl, rfl, hne, hnd⟩ := hc
      exact ⟨vSC, bCL, .inl hp, hb, ht, hne, hnd, hEq.1, hEq.2⟩
    · rename_i vSC vNW' pL pS bCL hp hb ht
      obtain ⟨hc, hEq⟩ := ite_some_none_eq_some hbTjM
      simp only [Prod.mk.injEq] at hEq
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hc
      obtain ⟨rfl, rfl, rfl, hne, hnd⟩ := hc
      exact ⟨vSC, bCL, .inr hp, hb, ht, hne, hnd, hEq.1, hEq.2⟩
    · cases hbTjM
  subst hscEq hclEq; clear hbTjM
  obtain ⟨bClearLoop, hbClearLoop, hok19a⟩ := Option.bind_eq_some_iff.mp hok19; clear hok19
  obtain ⟨⟨vIdxC_0, vNextCPhi_0, bidClearBody_0, bidClearDone_0⟩, hbClM, hok20⟩ := Option.bind_eq_some_iff.mp hok19a; clear hok19a
  split at hbClM; swap; · cases hbClM
  rename_i vIdxC aSC p0Cl vNextCPhi pBackCl vC aICl aOWCl aCCl bidClearBody bidClearDone hbClearLoopP hbClearLoopB hbClearLoopT
  obtain ⟨hbClC, hbClMEq⟩ := ite_some_none_eq_some hbClM; clear hbClM
  simp only [Prod.mk.injEq] at hbClMEq; obtain ⟨rfl, rfl, rfl, rfl⟩ := hbClMEq
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hbClC
  obtain ⟨hp0Cl, hpBackCl, hbidClNe, haSC, haICl, haOWCl, haCCl, hndClU⟩ := hbClC
  rw [hp0Cl, hpBackCl, haSC] at hbClearLoopP; rw [haICl, haOWCl] at hbClearLoopB; rw [haCCl] at hbClearLoopT
  clear hp0Cl hpBackCl haSC haICl haOWCl haCCl
  obtain ⟨bClearBody, hbClearBody, hok20a⟩ := Option.bind_eq_some_iff.mp hok20; clear hok20
  obtain ⟨hbClearBodyP, hok20b⟩ := guard_jp_ds hok20a; clear hok20a; rw [List.isEmpty_iff] at hbClearBodyP
  obtain ⟨hcbOk, hok21⟩ := guard_jp_ds hok20b; clear hok20b
  split at hcbOk; swap; · cases hcbOk
  rename_i vLocC locTypC locUC aS0Cb aS1Cb aICb vSlotIC aLocCb aSlotIC vNextCb aI2Cb bBackCb hbClearBodyB hbClearBodyT
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hcbOk
  obtain ⟨hlocUC, haS0Cb, haS1Cb, haICb, haLocCb, haSlotIC, haI2Cb, hbBackCb, hvNxtCb, hndCbU⟩ := hcbOk
  rw [hlocUC, haS0Cb, haS1Cb, haICb, haLocCb, haSlotIC, haI2Cb, hvNxtCb] at hbClearBodyB; rw [hbBackCb] at hbClearBodyT
  rw [hvNxtCb] at hndCbU
  clear hlocUC haS0Cb haS1Cb haICb haLocCb haSlotIC haI2Cb hbBackCb hvNxtCb
  obtain ⟨bClearDone, hbClearDone, hok21a⟩ := Option.bind_eq_some_iff.mp hok21; clear hok21
  obtain ⟨hcdOk, hok22a⟩ := guard_jp_ds hok21a; clear hok21a
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hcdOk
  obtain ⟨⟨hbClearDoneP, hbClearDoneB⟩, hbClearDoneT⟩ := hcdOk
  exact dynStringStore_n_run (regionLen := regionLen) (creations := creations) (I := I)
    (effects := effects) (rest := rest)
    huf hbn hfParams hbEnt hbPC hbNoFl
    hb0Head hb0P hb0B hb0T hslicePair hnd0U
    hb1 hb1P hb1B hb1T hbSpan hbSpanP hbSpanB hbSpanT hndSpanU
    hbSpanStore hbSpanStoreP hbSpanStoreB hbSpanStoreT hslPair hndStU
    hbAfterSpan hbAfterSpanP hbAfterSpanB hbAfterSpanT
    hbLoadOld hbLoadOldP hbLoadOldB hbLoadOldT hbidOldSLNe hndLoU
    hbOldShort hbOldShortP hbOldShortB hbOldShortT
    hbOldLong hbOldLongP hbOldLongB hbOldLongT hndOlU
    hbOldJoin hbOldJoinP hbOldJoinB hbOldJoinT hndOjU
    hbNewShort hbNewShortP hbNewShortB hbNewShortT hndNsU hskipShort
    hbShortStore hbShortStoreP hbShortStoreB hbShortStoreT hndSsU
    hbNewLong hbNewLongP hbNewLongB hbNewLongT hndNlU
    hbLongLoop hbLongLoopP hbLongLoopB hbLongLoopT hbidLlNe hndLlU
    hbLongBody hbLongBodyP hbLongBodyB hbLongBodyT hndLbU hskipLong
    hbTailJoin hbTJP hbTJB hbTJT hprevSLNe hndTJ
    hbClearLoop hbClearLoopP hbClearLoopB hbClearLoopT hbidClNe hndClU
    hbClearBody hbClearBodyP hbClearBodyB hbClearBodyT hndCbU
    hbClearDone hbClearDoneP hbClearDoneB hbClearDoneT
    hok22a hrel he harg1 hencEq hfitEnc henc256 hwrEnc hbud hrun

/-! ## Section 5: Whole-Function Recognizer Wrapper (`FuncPost` shape for `LibFunc.lean`) -/

def dynStringStoreRecOk (B : Budgets) (P : Program) (U : HModule) (r : FnRec) : Bool :=
  !B.isEmpty && decide (64 ≤ budgetOf B r.symbol) &&
  r.arity == 2 &&
  r.params == [⟨.param 0, .stateRef .storage⟩, ⟨.param 1, .snap .dynString⟩] &&
  r.ret == .erased &&
  match r.func? with
  | some fid => (dynStringStoreOk P U r.symbol fid).isSome
  | none => false

theorem dynStringStoreRecOk_body {B : Budgets} {P : Program} {U : HModule} {r : FnRec}
    (h : dynStringStoreRecOk B P U r = true) :
    ∃ f func owner proj dimpl res body,
      r.func? = some f ∧ P.funcs[f]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  unfold dynStringStoreRecOk at h
  simp only [Bool.and_eq_true, and_assoc] at h
  obtain ⟨_, _, _, _, _, hmatch⟩ := h
  cases hfid : r.func? with
  | none => simp [hfid] at hmatch
  | some fid =>
    rw [hfid] at hmatch
    obtain ⟨⟨revU, revN⟩, hdss⟩ := Option.isSome_iff_exists.mp hmatch
    unfold dynStringStoreOk at hdss
    obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.mp hdss
    obtain ⟨b, hbn, _⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨fn, o, p, d, res, hfn, hfk⟩ := bodyOf_func_kind hbn
    exact ⟨fid, fn, o, p, d, res, b, rfl, hfn, hfk⟩

theorem dynStringStoreRecOk_budget {B : Budgets} {P : Program} {U : HModule} {r : FnRec}
    (h : dynStringStoreRecOk B P U r = true) : 64 ≤ budgetOf B r.symbol := by
  unfold dynStringStoreRecOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h.2.1

theorem dynStringStoreRec_sound {B : Budgets} {P : Program} {S : HSection} {r : FnRec} {fid : FuncId}
    (hok : dynStringStoreRecOk B P S.module r = true)
    (hfid : r.func? = some fid)
    (regionLen : Nat) (creations : List (String × ByteArray)) (I : ExecutionEnv)
    {vs : List Fe.Sonatina.H.Val} {hs : Fe.Sonatina.H.State} {o : FOut}
    (hrun : ExecFunc S I r.symbol vs hs o)
    {G : W} {s : InterpState} {w : World}
    {args : Array Value} {effects : Array (Nat × Ref)} {rest : List Frame}
    (hbd : budgetOf B r.symbol > 0 → G.req0 + G.spent + budgetOf B r.symbol < heapBudget)
    (hargs : ArgsRelB G s r args effects vs)
    (hrel : StRel G s w hs) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → QuietB rest →
      ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧
        OutMatches out e) := by
  unfold dynStringStoreRecOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hok
  obtain ⟨_, hbud64, harity, hparams, hret, hmatch⟩ := hok
  rw [hfid] at hmatch
  obtain ⟨⟨revU, revN⟩, hdss⟩ := Option.isSome_iff_exists.mp hmatch
  obtain ⟨har, hvsLen, hparamsRel, _⟩ := hargs
  rw [hparams] at hvsLen hparamsRel
  have hargsPair : ∃ a0 a1, args = #[a0, a1] := by
    cases h : args.toList with
    | nil => simp [← Array.length_toList, h, harity] at har
    | cons a0 tl1 => cases tl1 with
      | nil => simp [← Array.length_toList, h, harity] at har
      | cons a1 tl2 => cases tl2 with
        | cons _ _ => simp [← Array.length_toList, h, harity] at har
        | nil => exact ⟨a0, a1, Array.toList_inj.mp h⟩
  obtain ⟨a0, a1, rfl⟩ := hargsPair
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> try (simp at hvsLen; done)
  have hr0 := hparamsRel 0 ⟨.param 0, .stateRef .storage⟩ v0 (by simp) rfl
  have hr1 := hparamsRel 1 ⟨.param 1, .snap .dynString⟩ v1 (by simp) rfl
  obtain ⟨a0', ha0', hvr0⟩ := hr0
  have ha0Eq : a0' = a0 := Option.some.inj (by simpa using ha0'.symm)
  subst a0'
  obtain ⟨a1', ha1', hvr1⟩ := hr1
  have ha1Eq : a1' = a1 := Option.some.inj (by simpa using ha1'.symm)
  subst a1'
  cases a0 with
  | ref r0 =>
    cases r0 with
    | host sp0 slot lane0 =>
      cases v0 with
      | int b0 slot' =>
        simp only [ValRel] at hvr0
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hvr0
        rcases hvr1 with hvr1Snap | ⟨_, hvr1Own⟩
        · -- Snapshot ref: `.ref (.cell cStr path)`
          cases a1 with
          | ref r1 =>
            cases r1 with
            | cell cStr path =>
              simp only [ValRel] at hvr1Snap
              obtain ⟨_, xStr, vStr, hcStr, hgetPath, hvrDs⟩ := hvr1Snap
              cases vStr with
              | agg xs =>
                cases v1 with
                | agg hs1 =>
                  simp only [ValRel] at hvrDs
                  obtain ⟨p, lenI, encI, blk, off, lenU, encU, e, rfl, rfl, he, rfl, rfl, rfl, rfl, hencEq, hfitEnc, henc256, hwrEnc⟩ := hvrDs
                  have hbud' : G.req0 + G.spent + 64 < heapBudget := by
                    have := hbd (by omega); omega
                  have hres := dynStringStore_sound (regionLen := regionLen) (creations := creations) (I := I)
                    (effects := effects) (rest := rest) hdss hrel he
                    (.inl ⟨cStr, path, xStr, rfl, hcStr, hgetPath⟩) hencEq hfitEnc henc256 hwrEnc hbud' hrun
                  refine ⟨fun vals hs' ho => ?_, fun out ho _ => hres.2 out ho⟩
                  obtain ⟨s', w', hck, hRet, hvals, hrel'⟩ := hres.1 vals hs' ho
                  subst hvals
                  exact ⟨G, unitValue, s', w', W.le_refl G, Nat.le_add_right _ _, hck, hRet,
                    by rw [hret]; trivial, hrel'⟩
                | _ => simp only [ValRel] at hvrDs
              | _ => cases v1 <;> simp only [ValRel] at hvrDs
            | _ => simp only [ValRel] at hvr1Snap
          | _ => simp only [ValRel] at hvr1Snap
        · -- Owned value: `.agg #[.ptr (e.addr + off), .int len, .int encSize]`
          cases a1 with
          | agg xs =>
            cases v1 with
            | agg hs1 =>
              simp only [ValRel] at hvr1Own
              obtain ⟨p, lenI, encI, blk, off, lenU, encU, e, rfl, rfl, he, rfl, rfl, rfl, rfl, hencEq, hfitEnc, henc256, hwrEnc⟩ := hvr1Own
              have hbud' : G.req0 + G.spent + 64 < heapBudget := by
                have := hbd (by omega); omega
              have hres := dynStringStore_sound (regionLen := regionLen) (creations := creations) (I := I)
                (effects := effects) (rest := rest) hdss hrel he
                (.inr rfl) hencEq hfitEnc henc256 hwrEnc hbud' hrun
              refine ⟨fun vals hs' ho => ?_, fun out ho _ => hres.2 out ho⟩
              obtain ⟨s', w', hck, hRet, hvals, hrel'⟩ := hres.1 vals hs' ho
              subst hvals
              exact ⟨G, unitValue, s', w', W.le_refl G, Nat.le_add_right _ _, hck, hRet,
                by rw [hret]; trivial, hrel'⟩
            | _ => simp only [ValRel] at hvr1Own
          | _ => cases v1 <;> simp only [ValRel] at hvr1Own
      | _ => simp only [ValRel] at hvr0
    | _ => cases v0 <;> simp only [ValRel] at hvr0
  | _ => cases v0 <;> simp only [ValRel] at hvr0

end Fe.Link2.DynString
