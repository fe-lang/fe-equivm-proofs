import Fe.Sonatina.Link2.ExecM
import Fe.Sonatina.Link2.DynStringCheck
import Fe.Sonatina.Link2.SlotSteps
import Fe.Sonatina.Link2.Templates
import Fe.Sonatina.Link2.Ops
import Fe.Sonatina.Link2.MappingSlotHelpers

/-!
# Soundness of `std::evm::sol_slot::SolSlot::write<T>` & `SolWord::set<T>` (M5b)

Proves `solSlotWrite_sound` for `SolSlot::write<u8>` (and any narrow unsigned packed scalar
`0 < bits < 256`, `bits ≠ 1`), using `ExecFuncM` / `CalleeOk` to delegate `field_shift`,
`field_mask`, and `SolPacked::to_packed` directly to `FuncSim`'s induction hypothesis.
-/

namespace Fe.Link2.SolSlotWrite

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem Fe.Link2 Fe.Link2.Events
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp IRes TRes
  ExecBody ExecBlocks ExecFunc BOut FOut MByte MemBlock align32 heapBudget)

/-! ### Section 1: Checkers and Callee Extraction -/

/-- Check that `b.inputs` binds params `0, 1, 2` directly to values `0, 1, 2` with no session copies or effects. -/

private def uSingleBlock? (U : HModule) (g : String) :
    Option (List (Nat × Fe.Sonatina.Ty) × HBlock) :=
  match U.func? g with
  | some f =>
    match f.blocks with
    | [b] => if b.phis.isEmpty then some (f.params, b) else none
    | [b0, b1] =>
      if b0.phis.isEmpty && b0.body.isEmpty && b0.term == .base (.jump b1.id) &&
         b0.id != b1.id && b1.phis.isEmpty then
        some (f.params, b1)
      else none
    | _ => none
  | none => none

private theorem uSingleBlock_enter {S : HSection} {I : ExecutionEnv}
    {M : String → List Fe.Sonatina.H.Val → Fe.Sonatina.H.State → FOut → Prop}
    {setU : String} {params : List (Nat × Fe.Sonatina.Ty)} {b1 : HBlock}
    {vs : List Fe.Sonatina.H.Val} {hs : Fe.Sonatina.H.State} {o : FOut}
    (hu : uSingleBlock? S.module setU = some (params, b1))
    (hrun : ExecFuncM S I M setU vs hs o) :
    ∃ fU env0 prev, S.module.func? setU = some fU ∧ fU.params = params ∧
      fU.block? b1.id = some b1 ∧ b1.phis = [] ∧
      bindVals S.module.structs {} params vs = some env0 ∧
      ExecBlocksM S I M fU env0 prev b1.id hs o := by
  unfold uSingleBlock? at hu
  cases huf : S.module.func? setU with
  | none => simp [huf] at hu
  | some fU =>
    rw [huf] at hu; dsimp only at hu
    cases hrun with
    | mk hf' he' hp' hr' =>
      rw [huf] at hf'; cases hf'
      cases hblks : fU.blocks with
      | nil => simp [hblks] at hu
      | cons b0 rest =>
        cases rest with
        | nil =>
          rw [hblks] at hu he'
          simp only [List.head?_cons, Option.some.injEq] at he'; subst he'
          dsimp only at hu
          split at hu; swap; · cases hu
          rename_i hph
          simp only [Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          exact ⟨fU, _, none, rfl, rfl, by simp [Fe.Sonatina.H.HFunc.block?, hblks],
            by simpa [List.isEmpty_iff] using hph, hp', hr'⟩
        | cons b1' rest2 =>
          cases rest2 with
          | cons _ _ => simp [hblks] at hu
          | nil =>
            rw [hblks] at hu he'
            simp only [List.head?_cons, Option.some.injEq] at he'; subst he'
            dsimp only at hu
            split at hu; swap; · cases hu
            rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.isEmpty_iff] at hcond
            obtain ⟨⟨⟨⟨hb0p, hb0b⟩, hb0t⟩, hne⟩, hb1p⟩ := hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hu
            obtain ⟨rfl, rfl⟩ := hu
            have hb0f : fU.block? b0.id = some b0 := by simp [Fe.Sonatina.H.HFunc.block?, hblks]
            have hb1f : fU.block? b1'.id = some b1' := by
              simp [Fe.Sonatina.H.HFunc.block?, hblks, hne]
            have hstep : ∀ {env}, Fe.Sonatina.H.enter S.module.structs env none b0 = some env := by
              intro env; simp [Fe.Sonatina.H.enter, hb0p, bindVals]
            cases hr' with
            | goto hb' he0 hbodyM ht' hnext =>
              rw [hb0f] at hb'; cases hb'
              rw [hstep] at he0; cases he0
              rw [hb0b] at hbodyM; cases hbodyM
              rw [hb0t] at ht'; simp [stepTerm] at ht'; subst ht'
              exact ⟨fU, _, some b0.id, rfl, rfl, hb1f, hb1p, hp', hnext⟩
            | ret hb' _ hbodyM ht' =>
              rw [hb0f] at hb'; cases hb'
              rw [hb0b] at hbodyM; cases hbodyM
              rw [hb0t] at ht'; simp [stepTerm] at ht'
            | halt hb' _ hbodyM ht' =>
              rw [hb0f] at hb'; cases hb'
              rw [hb0b] at hbodyM; cases hbodyM
              rw [hb0t] at ht'; simp [stepTerm] at ht'
            | bodyHalt hb' _ hbodyM =>
              rw [hb0f] at hb'; cases hb'
              rw [hb0b] at hbodyM; cases hbodyM

private def simpleNoFlags (b : Body) : Bool :=
  match b.drops with
  | none => true
  | some d => d.flags.isEmpty && d.updates.isEmpty

private def callArgsIs (args : Array Operand) (effs : Array EffectArg) (vs : List ValueId) : Bool :=
  effs.isEmpty && args.toList.map (·.value) == vs

def nonCapVal (P : Program) (b : Body) (v : ValueId) : Bool :=
  match b.values[v]? with
  | some vi => P.types[vi.ty]?.isSome && !capTy P vi.ty
  | none => false

def inputsAre3 (P : Program) (b : Body) : Bool :=
  nonCapVal P b 1 && nonCapVal P b 2 &&
  match b.inputs.toList with
  | [⟨.param 0 _ false, .value 0⟩, ⟨.param 1 _ false, .value 1⟩, ⟨.param 2 _ false, .value 2⟩] => true
  | _ => false

private theorem inputsAre3_values_size {P : Program} {b : Body} (h : inputsAre3 P b = true) :
    3 ≤ b.values.size := by
  unfold inputsAre3 at h
  simp only [Bool.and_eq_true] at h
  have hnc2 := h.1.2
  unfold nonCapVal at hnc2
  cases hv2 : b.values[2]? with
  | none => simp [hv2] at hnc2
  | some _ => have ⟨hlt, _⟩ := Array.getElem?_eq_some_iff.mp hv2; omega

/-- Check that `ty` is a 1-field struct whose field 0 is unsigned `u256`. -/
def isSingleU256StructN (P : Program) (ty : TypeId) : Bool :=
  match P.types[ty]? with
  | some info =>
    match info.kind with
    | .struct fs =>
      match fs.toList with
      | [f0] => Fe.Link2.Events.isIntTy P f0.ty 256 false
      | _ => false
    | _ => false
  | none => false

/-- Check that `sconstInt? P c == some k` and the constant's int value has type `u256`. -/
def sconstU256? (P : Program) (c : SConst) : Option Nat :=
  match c with
  | .value (.int ty lit) | .ref _ _ (some (.int ty lit)) =>
    if Fe.Link2.Events.isIntTy P ty 256 false && 0 ≤ lit.val && lit.val < (2 ^ 256 : Int) then
      some lit.val.toNat
    else none
  | _ => none

/-- Check that `b.values[v]?` exists and has type `u256` (`isIntTy P ty 256 false`). -/
def valIsU256 (P : Program) (b : Body) (v : ValueId) : Bool :=
  match b.values[v]? with
  | some vi => Fe.Link2.Events.isIntTy P vi.ty 256 false
  | none => false

/-- Extract `[gShiftU, gMaskU, gPackU]` from `SolWord::set<T>`. -/
def solWordSetCallees (U : HModule) (setU : String) : List String :=
  match uSingleBlock? U setU with
  | some (_, b1) =>
    match b1.body with
    | [⟨_, .base (.call gShift _)⟩,
       ⟨_, .base (.call gMask _)⟩,
       _, _, _, _, _,
       ⟨_, .base (.call gPack _)⟩,
       _, _, _, _, _] => [gShift, gMask, gPack]
    | _ => []
  | none => []

/-- Extract the delegated callees `[gShiftU, gMaskU, gPackU]` from `SolSlot::write<T>`. -/
def solSlotWriteCallees (U : HModule) (gU : String) : List String :=
  match U.func? gU with
  | some f =>
    match f.blocks.head? with
    | some b0 =>
      match b0.body, b0.term with
      | [⟨[_], .objAlloc _⟩], .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          match b1.body, b1.term with
          | [], .base (.br (.imm 1 0) _ bidPart) =>
            match f.block? bidPart with
            | some bPart =>
              match bPart.body with
              | [_, _, _, ⟨[], .base (.call setU _)⟩, _, _, _] => solWordSetCallees U setU
              | _ => []
            | none => []
          | _, _ => []
        | none => []
      | _, _ => []
    | none => []
  | none => []

/-- Tight structural checker for `SolWord::set<T>` (verified for soundness). -/
def solWordSetRecOk (B : Budgets) (P : Program) (U : HModule) (fns : List FnRec)
    (setU : String) (setN : FuncId) (wTy : Fe.Sonatina.Ty) (bits : Nat) (myBudget : Nat) : Bool :=
  match uSingleBlock? U setU, Fe.Link2.Events.bodyOf P setN with
  | some ([(vObj, .objRef wTy'), (vOff, .int 256), (vVal, .int bits')], b1), some b =>
    wTy' == wTy && bits' == bits &&
    Fe.Link2.DynString.isSingleI256Struct U wTy &&
    0 < bits && bits != 1 && bits < 256 && Fe.Sonatina.H.widths.contains bits &&
    b.entry == 0 && b.paramCount == 3 && b.blocks.size == 1 && b.roots.isEmpty &&
    simpleNoFlags b && inputsAre3 P b &&
    (match b.values[0]? with
     | some vi =>
       match P.types[vi.ty]? with
       | some ti =>
         match ti.kind with
         | .capability .«mut» wordTy => isSingleU256StructN P wordTy
         | _ => false
       | none => false
     | none => false) &&
    match b1.body, b1.term, b.blocks[0]? with
    | [⟨[(vSh, .int 256)], .base (.call gShiftU [.var aOff, .imm 256 bits1])⟩,
       ⟨[(vFm, .int 256)], .base (.call gMaskU [.imm 256 bits2])⟩,
       ⟨[(vMask, .int 256)], .base (.bin .shl (.var aSh1) (.var aFm))⟩,
       ⟨[(vP0, .objRef (.int 256))], .objProj wTy1 (.var aObj0) [.imm 256 0]⟩,
       ⟨[(vCur, .int 256)], .objLoad (.int 256) (.var aP0)⟩,
       ⟨[(vNotM, .int 256)], .base (.not (.var aMask1))⟩,
       ⟨[(vClr, .int 256)], .base (.bin .and (.var aCur) (.var aNotM))⟩,
       ⟨[(vPk, .int 256)], .base (.call gPackU [.var aVal])⟩,
       ⟨[(vShV, .int 256)], .base (.bin .shl (.var aSh2) (.var aPk))⟩,
       ⟨[(vMaskedV, .int 256)], .base (.bin .and (.var aShV) (.var aMask2))⟩,
       ⟨[(vNew, .int 256)], .base (.bin .or (.var aClr) (.var aMaskedV))⟩,
       ⟨[(vP1, .objRef (.int 256))], .objProj wTy2 (.var aObj1) [.imm 256 0]⟩,
       ⟨[], .objStore (.int 256) (.var aP1) (.var aNew)⟩],
      .base (.ret []),
      some nb0 =>
      bits1 == bits && bits2 == bits && wTy1 == wTy && wTy2 == wTy &&
      aOff == vOff && aSh1 == vSh && aFm == vFm && aObj0 == vObj && aP0 == vP0 &&
      aMask1 == vMask && aCur == vCur && aNotM == vNotM && aVal == vVal &&
      aSh2 == vSh && aPk == vPk && aShV == vShV && aMask2 == vMask &&
      aClr == vClr && aMaskedV == vMaskedV && aObj1 == vObj && aP1 == vP1 && aNew == vNew &&
      vObj != vOff && vObj != vVal && vOff != vVal &&
      vVal != vSh && vVal != vFm && vVal != vMask && vVal != vP0 && vVal != vCur && vVal != vNotM && vVal != vClr &&
      vObj != vSh && vObj != vFm && vObj != vMask && vObj != vP0 && vObj != vCur && vObj != vNotM && vObj != vClr &&
      vObj != vPk && vObj != vShV && vObj != vMaskedV && vObj != vNew &&
      vSh != vFm && vSh != vMask && vSh != vP0 && vSh != vCur && vSh != vNotM && vSh != vClr && vSh != vPk &&
      vMask != vP0 && vMask != vCur && vMask != vNotM && vMask != vClr && vMask != vPk && vMask != vShV &&
      vCur != vNotM &&
      vClr != vPk && vClr != vShV && vClr != vMaskedV &&
      vNew != vP1 &&
      nb0.params.isEmpty &&
      ((match nb0.terminator with | .return none => true | _ => false) &&
      match nb0.statements.toList with
      | [st0, st1, st2, st3, st4, st5, st6, st7, st8, st9, st10, st11, st12, st13, st14, st15] =>
        (match st0.kind, st1.kind, st2.kind, st3.kind with
        | .define vB1 (.const cb1), .define vSh0 (.call _ gShiftN aShift eShift),
          .define vShN (.forward fSh), .define vB2 (.const cb2) =>
        (match st4.kind, st5.kind, st6.kind, st7.kind with
        | .define vFmN (.call _ gMaskN aMask eMask), .define vM0 (.binary .shl opFm opSh1),
          .define vMN (.forward fM), .define vCurN (.load plLd _) =>
        (match st8.kind, st9.kind, st10.kind, st11.kind with
        | .define vNotMN (.unary .bitNot opM1), .define vClrN (.binary .bitAnd opCur opNotM),
          .define vPkN (.call _ gPackN aPack ePack), .define vShVN (.binary .shl opPk opSh2) =>
        (match st12.kind, st13.kind, st14.kind, st15.kind with
        | .define vMskVN (.binary .bitAnd opShV opM2), .define vNewN (.binary .bitOr opClr opMskV),
          .store plSt svNew, .define vUnit (.const (.value .unit)) =>
        sconstU256? P cb1 == some bits && sconstU256? P cb2 == some bits &&
        callArgsIs aShift eShift [1, vB1] &&
        fSh.value == vSh0 &&
        callArgsIs aMask eMask [vB2] &&
        opFm.value == vFmN && opSh1.value == vShN &&
        fM.value == vM0 &&
        plLd.base == .capabilityTarget 0 && plLd.path == #[.field 0] &&
        Fe.Link2.Events.isIntTy P plLd.ty 256 false &&
        opM1.value == vMN &&
        opCur.value == vCurN && opNotM.value == vNotMN &&
        callArgsIs aPack ePack [2] &&
        opPk.value == vPkN && opSh2.value == vShN &&
        opShV.value == vShVN && opM2.value == vMN &&
        opClr.value == vClrN && opMskV.value == vMskVN &&
        plSt.base == .capabilityTarget 0 && plSt.path == #[.field 0] &&
        Fe.Link2.Events.isIntTy P plSt.ty 256 false && svNew.value == vNewN &&
        vB1 < b.values.size && vSh0 < b.values.size && vShN < b.values.size &&
        vB2 < b.values.size && vFmN < b.values.size && vM0 < b.values.size && vMN < b.values.size &&
        vCurN < b.values.size && vNotMN < b.values.size && vClrN < b.values.size &&
        vPkN < b.values.size && vShVN < b.values.size && vMskVN < b.values.size &&
        vNewN < b.values.size && vUnit < b.values.size &&
        vB1 != 1 && vB1 != 0 && vB1 != 2 &&
        vSh0 != 0 && vSh0 != 2 &&
        vShN != 0 && vShN != 2 && vShN != vB2 && vShN != vFmN && vShN != vM0 && vShN != vMN &&
        vShN != vCurN && vShN != vNotMN && vShN != vClrN && vShN != vPkN &&
        vB2 != 0 && vB2 != 2 &&
        vFmN != 0 && vFmN != 2 &&
        vM0 != 0 && vM0 != 2 &&
        vMN != 0 && vMN != 2 && vMN != vCurN && vMN != vNotMN && vMN != vClrN && vMN != vPkN && vMN != vShVN &&
        vCurN != 0 && vCurN != 2 && vCurN != vNotMN &&
        vNotMN != 0 && vNotMN != 2 &&
        vClrN != 0 && vClrN != 2 && vClrN != vPkN && vClrN != vShVN && vClrN != vMskVN &&
        vPkN != 0 && vShVN != 0 && vMskVN != 0 && vNewN != 0 &&
        valIsU256 P b vFmN && valIsU256 P b vMN && valIsU256 P b vCurN &&
        valIsU256 P b vPkN && valIsU256 P b vShVN && valIsU256 P b vClrN &&
        (match recOf fns gShiftU, recOf fns gMaskU, recOf fns gPackU with
        | some rShift, some rMask, some rPack =>
          rShift.func? == some gShiftN && rShift.arity == 2 &&
          rShift.params == [⟨.param 0, .word 256 false⟩, ⟨.param 1, .word 256 false⟩] &&
          rShift.ret == .word 256 false &&
          (Fe.Link2.Events.bodyOf P gShiftN).isSome &&
          rMask.func? == some gMaskN && rMask.arity == 1 &&
          rMask.params == [⟨.param 0, .word 256 false⟩] &&
          rMask.ret == .word 256 false &&
          (Fe.Link2.Events.bodyOf P gMaskN).isSome &&
          rPack.func? == some gPackN && rPack.arity == 1 &&
          rPack.params == [⟨.param 0, .word bits false⟩] &&
          rPack.ret == .word 256 false &&
          (Fe.Link2.Events.bodyOf P gPackN).isSome &&
          budgetOf B gShiftU + budgetOf B gMaskU + budgetOf B gPackU ≤ myBudget
        | _, _, _ => false)
        | _, _, _, _ => false)
        | _, _, _, _ => false)
        | _, _, _, _ => false)
        | _, _, _, _ => false)
      | _ => false)
    | _, _, _ => false
  | _, _ => false

/-- Tight structural checker for `SolSlot::write<T>` (verified for soundness). -/
def solSlotWriteRecOk (B : Budgets) (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Bool :=
  match r.origin, r.params, r.ret with
  | .body fid ps false, [⟨.param 0, .stateRef .storage⟩, ⟨.param 1, .word 256 false⟩, ⟨.param 2, .word bits false⟩], .erased =>
    ps.length == 3 && 0 < bits && bits != 1 && bits < 256 && Fe.Sonatina.H.widths.contains bits &&
    match U.func? r.symbol, Fe.Link2.Events.bodyOf P fid with
    | some f, some b =>
      match f.params, f.blocks.head? with
      | [(vSlot, .int 256), (vOff, .int 256), (vVal, .int bits')], some b0 =>
        bits' == bits &&
        b.entry == 0 && b.paramCount == 3 && b.blocks.size == 4 && b.roots.size == 1 &&
        simpleNoFlags b && inputsAre3 P b &&
        (match b.values[0]? with
         | some vi =>
           match P.types[vi.ty]? with
           | some ti =>
             match ti.kind with
             | .capability _ solSlotTy =>
               pinnedSpace P solSlotTy .storage == .storage &&
               match walkState0? P .storage solSlotTy [.field 0, .field 0] with
               | some (.storage, leaf) => Fe.Link2.Events.isIntTy P leaf 256 false
               | _ => false
             | _ => false
           | none => false
         | none => false) &&
        (match b.roots[0]? with
         | some ri =>
           match ri.kind with
           | .localSlot _ => isSingleU256StructN P ri.ty
           | _ => false
         | none => false) &&
        match b0.body, b0.term with
        | [⟨[(vObj, .objRef wTy)], .objAlloc wTy'⟩], .base (.jump bid1) =>
          Fe.Link2.DynString.isSingleI256Struct U wTy && wTy' == wTy &&
          vSlot != vOff && vSlot != vVal && vOff != vVal &&
          vObj != vSlot && vObj != vOff && vObj != vVal &&
          match f.block? bid1 with
          | some b1 =>
            b1.phis.isEmpty &&
            match b1.body, b1.term with
            | [], .base (.br (.imm 1 0) _ bidPart) =>
              match f.block? bidPart with
              | some bPart =>
                bPart.phis.isEmpty &&
                match bPart.body, bPart.term with
                | [⟨[(vOld, .int 256)], .base (.evm .sload [.var aSlot0])⟩,
                   ⟨[(vAgg, wTy1)], .aggMake wTy2 [.op (.var aOld)]⟩,
                   ⟨[], .objStore wTy3 (.var aObj0) (.var aAgg)⟩,
                   ⟨[], .base (.call setU [.var aObj1, .var aOff, .var aVal])⟩,
                   ⟨[(vP0, .objRef (.int 256))], .objProj wTy4 (.var aObj2) [.imm 256 0]⟩,
                   ⟨[(vNew, .int 256)], .objLoad (.int 256) (.var aP0)⟩,
                   ⟨[], .base (.evm .sstore [.var aSlot1, .var aNew])⟩],
                  .base (.jump bidEnd) =>
                  aSlot0 == vSlot && wTy1 == wTy && wTy2 == wTy && wTy3 == wTy && wTy4 == wTy &&
                  aOld == vOld && aObj0 == vObj && aAgg == vAgg && aObj1 == vObj &&
                  aOff == vOff && aVal == vVal && aObj2 == vObj && aP0 == vP0 &&
                  aSlot1 == vSlot && aNew == vNew &&
                  vSlot != vOld && vSlot != vAgg && vSlot != vP0 && vSlot != vNew &&
                  vOff != vOld && vOff != vAgg &&
                  vVal != vOld && vVal != vAgg &&
                  vObj != vOld && vObj != vAgg &&
                  vOld != vAgg &&
                  Fe.Link2.Events.reachesEmptyRet f 3 bidEnd &&
                  match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
                  | some nb0, some nb2, some nb3 =>
                    nb0.params.isEmpty && nb2.params.isEmpty && nb3.params.isEmpty &&
                    nb3.statements.isEmpty && (match nb3.terminator with | .return none => true | _ => false) &&
                    (match nb0.statements.toList, nb0.terminator with
                     | [⟨_, .define vB (.const cb)⟩, ⟨_, .define v256 (.const c256)⟩,
                        ⟨_, .define vEq (.binary (.comp .eq) opB op256)⟩],
                       .branch cnd _ eT =>
                       sconstU256? P cb == some bits && sconstU256? P c256 == some 256 &&
                       opB.value == vB && op256.value == v256 &&
                       cnd.value == vEq && eT.block == 2 && eT.args.isEmpty &&
                       vB < b.values.size && v256 < b.values.size && vEq < b.values.size &&
                       vB != 0 && vB != 1 && vB != 2 &&
                       v256 != 0 && v256 != 1 && v256 != 2 && v256 != vB &&
                       vEq != 0 && vEq != 1 && vEq != 2 && valIsU256 P b vB
                     | _, _ => false) &&
                    ((match nb2.terminator with | .goto ⟨3, a⟩ => a.isEmpty | _ => false) &&
                     match nb2.statements.toList with
                     | [st0, st1, st2, st3, st4, st5, st6, st7, st8, st9, st10] =>
                       (match st0.kind, st1.kind, st2.kind, st3.kind with
                       | .define vOldN (.load plLd _), .define vAggN (.aggregateMake _ fsAgg),
                         .define vFwdN (.forward opFwd), .store plR0 opStore0 =>
                       (match st4.kind, st5.kind, st6.kind, st7.kind with
                       | .define vBrw (.borrow plB .«mut» none), .define vCallRes (.call _ setN aSet eSet),
                         .«end» acc, .define vLd2 (.load plR0f _) =>
                       (match st8.kind, st9.kind, st10.kind with
                       | .store plSt svLd2, .define vU0 (.const (.value .unit)),
                         .define vU1 (.forward opU) =>
                       plLd.base == .capabilityTarget 0 && plLd.path == #[.field 0, .field 0] &&
                       Fe.Link2.Events.isIntTy P plLd.ty 256 false &&
                       (match fsAgg.toList with | [op0] => op0.value == vOldN | _ => false) &&
                       opFwd.value == vAggN &&
                       plR0.base == .root 0 && plR0.path.isEmpty && opStore0.value == vFwdN &&
                       plB.base == .root 0 && plB.path.isEmpty &&
                       callArgsIs aSet eSet [vBrw, 1, 2] &&
                       acc == vBrw &&
                       plR0f.base == .root 0 && plR0f.path == #[.field 0] &&
                       Fe.Link2.Events.isIntTy P plR0f.ty 256 false &&
                       plSt.base == .capabilityTarget 0 && plSt.path == #[.field 0, .field 0] &&
                       Fe.Link2.Events.isIntTy P plSt.ty 256 false &&
                       svLd2.value == vLd2 && opU.value == vU0 &&
                       vOldN < b.values.size && vAggN < b.values.size && vFwdN < b.values.size &&
                       vBrw < b.values.size && vCallRes < b.values.size && vLd2 < b.values.size &&
                       vU0 < b.values.size && vU1 < b.values.size &&
                       vOldN != 0 && vOldN != 1 && vOldN != 2 &&
                       vAggN != 0 && vAggN != 1 && vAggN != 2 &&
                       vFwdN != 0 && vFwdN != 1 && vFwdN != 2 &&
                       vBrw != 0 && vBrw != 1 && vBrw != 2 &&
                       vCallRes != 0 && vLd2 != 0 && vU0 != 0 && vU1 != 0 &&
                       solWordSetRecOk B P U fns setU setN wTy bits (budgetOf B r.symbol)
                       | _, _, _ => false)
                       | _, _, _, _ => false)
                       | _, _, _, _ => false)
                     | _ => false)
                  | _, _, _ => false
                | _, _ => false
              | none => false
            | _, _ => false
          | none => false
        | _, _ => false
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

/-! ### Section 2: Single-Word Temporary Object Lemmas -/

private abbrev singleWordTy : Fe.Sonatina.Ty := .array (.int 256) 1
private abbrev singleWordCls : Class := .agg (.cons (.word 256 false) .nil)

private theorem singleWord_hType (structs : List (String × List Fe.Sonatina.Ty)) :
    Fe.Sonatina.H.Ty.hType structs Fe.Sonatina.H.sizeFuel singleWordTy = true := by
  simp [singleWordTy, Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.widths]

private theorem singleWord_sizeOf (structs : List (String × List Fe.Sonatina.Ty)) :
    Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel singleWordTy = some 32 := by
  simp [singleWordTy, Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.sizeOf]

private theorem singleWord_tyMatch (structs : List (String × List Fe.Sonatina.Ty)) :
    tyMatchesClass structs Fe.Sonatina.H.sizeFuel singleWordTy singleWordCls = true := by
  simp [singleWordTy, singleWordCls, Fe.Sonatina.H.sizeFuel, tyMatchesClass,
    Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.widths, matchFields]

private theorem singleWord_cellFree : singleWordCls.cellFree = true := rfl

private theorem isSingleI256Struct_spec {U : HModule} {wTy : Fe.Sonatina.Ty}
    (h : Fe.Link2.DynString.isSingleI256Struct U wTy = true) :
    ∃ name, wTy = .struct name ∧ U.structs.lookup name = some [.int 256] := by
  unfold Fe.Link2.DynString.isSingleI256Struct at h
  cases wTy with
  | struct name => exact ⟨name, rfl, by simpa using h⟩
  | _ => cases h

private theorem singleStruct_props {structs : List (String × List Fe.Sonatina.Ty)} {name : String}
    (hl : structs.lookup name = some [.int 256]) :
    Fe.Sonatina.H.Ty.hType structs Fe.Sonatina.H.sizeFuel (.struct name) = true ∧
    Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel (.struct name) = some 32 ∧
    (∀ st : Fe.Sonatina.H.State, Fe.Sonatina.H.gepOffset structs st.word (.ptr (.struct name)) [.int 256 0, .int 256 0] = some 0) ∧
    (∀ x, x < 2 ^ 256 → (Fe.Sonatina.H.Val.agg [.int 256 x]).fitsIn structs (.struct name) = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.Ty.hType, hl, Fe.Sonatina.H.widths]
  · simp [Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.sizeOf, hl]
  · intro st
    simp [Fe.Sonatina.H.gepOffset, Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.sizeOf,
      hl, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
  · intro x hx
    simp only [Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.Ty.fieldTys, hl, beq_self_eq_true, Bool.true_and, Bool.and_true, decide_eq_true_eq]; exact hx

private theorem agg_int256_cells (x : Nat) :
    (Fe.Sonatina.H.Val.agg [.int 256 x]).cells = (Fe.Sonatina.H.Val.int 256 x).cells := by
  simp [Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll]

private theorem loadTy_congr {structs : List (String × List Fe.Sonatina.Ty)}
    {hs1 hs : Fe.Sonatina.H.State} {b : Nat}
    (hload : ∀ o ty, hs1.load b o ty = hs.load b o ty) :
    ∀ fuel o ty, hs1.loadTy structs b fuel o ty = hs.loadTy structs b fuel o ty := by
  intro fuel
  induction fuel with
  | zero => intro o ty; cases ty <;> simp [Fe.Sonatina.H.State.loadTy, hload]
  | succ f ih =>
    have hfold : ∀ (o : Nat) (l : List Fe.Sonatina.Ty) (acc : List Fe.Sonatina.H.Val × Nat),
        l.foldlM (fun acc t => do let (v, m) ← hs1.loadTy structs b f (o + acc.2) t; return (acc.1 ++ [v], acc.2 + m)) acc =
        l.foldlM (fun acc t => do let (v, m) ← hs.loadTy structs b f (o + acc.2) t; return (acc.1 ++ [v], acc.2 + m)) acc := by
      intro o l
      induction l with
      | nil => intro acc; rfl
      | cons t ts iht =>
        intro acc
        simp only [List.foldlM_cons, ih (o + acc.2) t]
        cases hs.loadTy structs b f (o + acc.2) t with
        | none => rfl
        | some vm => exact iht _
    intro o ty
    cases ty with
    | int _ | ptr _ | objRef _ => simp [Fe.Sonatina.H.State.loadTy, hload]
    | array elem len =>
      simp only [Fe.Sonatina.H.State.loadTy, Bind.bind, Option.bind, Pure.pure]
      cases Fe.Sonatina.Ty.fieldTys structs (.array elem len) with
      | none => rfl
      | some tys => exact congrArg (Option.bind · fun x => some (Fe.Sonatina.H.Val.agg x.1, x.2)) (hfold o tys ([], 0))
    | struct name =>
      simp only [Fe.Sonatina.H.State.loadTy, Bind.bind, Option.bind, Pure.pure]
      cases Fe.Sonatina.Ty.fieldTys structs (.struct name) with
      | none => rfl
      | some tys => exact congrArg (Option.bind · fun x => some (Fe.Sonatina.H.Val.agg x.1, x.2)) (hfold o tys ([], 0))
    | enum _ | unit | constRef _ => rfl

private theorem loadV_congr {structs : List (String × List Fe.Sonatina.Ty)}
    {hs1 hs : Fe.Sonatina.H.State} {b : Nat}
    (hcells : ∀ o len, hs1.cellsAt b o len = hs.cellsAt b o len)
    (hload : ∀ o ty, hs1.load b o ty = hs.load b o ty) :
    ∀ fuel o ty, hs1.loadV structs b fuel o ty = hs.loadV structs b fuel o ty := by
  intro fuel
  induction fuel with
  | zero => intro o ty; cases ty <;> simp [Fe.Sonatina.H.State.loadV, hcells, hload]
  | succ f ih =>
    have hfold : ∀ (base : Nat) (l : List Fe.Sonatina.Ty) (acc : List Fe.Sonatina.H.Val × Nat),
        l.foldlM (fun acc t => do let (v, m) ← hs1.loadV structs b f (base + acc.2) t; return (acc.1 ++ [v], acc.2 + m)) acc =
        l.foldlM (fun acc t => do let (v, m) ← hs.loadV structs b f (base + acc.2) t; return (acc.1 ++ [v], acc.2 + m)) acc := by
      intro base l
      induction l with
      | nil => intro acc; rfl
      | cons t ts iht =>
        intro acc
        simp only [List.foldlM_cons, ih (base + acc.2) t]
        cases hs.loadV structs b f (base + acc.2) t with
        | none => rfl
        | some vm => exact iht _
    intro o ty
    cases ty with
    | int _ | ptr _ | objRef _ => simp [Fe.Sonatina.H.State.loadV, hcells, hload]
    | enum name =>
      simp only [Fe.Sonatina.H.State.loadV, Bind.bind, Option.bind, Pure.pure]
      cases Fe.Sonatina.H.enumEntry structs name with
      | none => rfl
      | some ev =>
        rcases ev with ⟨tb, vs⟩
        dsimp only
        rw [hcells, hload]
        cases (if (hs.cellsAt b o 32).all MByte.written = true then Option.map (fun x => (x, 32)) (hs.load b o (.int tb)) else none) with
        | none => rfl
        | some p =>
          rcases p with ⟨tag, mtag⟩
          cases tag with
          | int tb' t =>
            dsimp only
            split
            · cases structs.lookup (Fe.Sonatina.H.variantName name t) with
              | none => rfl
              | some tys =>
                exact congrArg (Option.bind · fun fs => Option.bind (Fe.Sonatina.H.sizeOf structs (f + 1) (.enum name)) fun n => some (Fe.Sonatina.H.Val.agg [.int tb' t, .agg fs.1], n)) (hfold (o + 32) tys ([], 0))
            · rfl
          | _ => rfl
    | array elem len =>
      simp only [Fe.Sonatina.H.State.loadV, Bind.bind, Option.bind, Pure.pure]
      cases Fe.Sonatina.Ty.fieldTys structs (.array elem len) with
      | none => rfl
      | some tys => exact congrArg (Option.bind · fun x => some (Fe.Sonatina.H.Val.agg x.1, x.2)) (hfold o tys ([], 0))
    | struct name =>
      simp only [Fe.Sonatina.H.State.loadV, Bind.bind, Option.bind, Pure.pure]
      cases Fe.Sonatina.Ty.fieldTys structs (.struct name) with
      | none => rfl
      | some tys => exact congrArg (Option.bind · fun x => some (Fe.Sonatina.H.Val.agg x.1, x.2)) (hfold o tys ([], 0))
    | unit | constRef _ => rfl

private theorem pairwise_ne_of_mem {α : Type} {R : α → α → Prop} {l : List α} {a b : α}
    (hpw : l.Pairwise R) (hsym : ∀ x y, R x y → R y x) (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact hx b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hsym _ _ (hx a ha')
      · exact ih hxs ha' hb'

private theorem uInt256OfByteArray_wordBytes (x : Nat) (hx : x < 2 ^ 256) :
    (uInt256OfByteArray (Fe.Sonatina.H.wordBytes x)).toNat = x := by
  rw [Fe.Sonatina.H.wordBytes, Reasoning.Theory.uInt256OfByteArray_toByteArray, UInt256.toNat_ofNat_of_lt hx]

private theorem load_after_write_word {hs : Fe.Sonatina.H.State} {b x : Nat}
    (hb : ObjBlock hs b 32) (hx : x < 2 ^ 256) :
    let hs' := hs.write (.at b 0) (Fe.Sonatina.H.Val.int 256 x).cells
    (hs'.cellsAt b 0 32).all MByte.written = true ∧
    hs'.load b 0 (.int 256) = some (.int 256 x) ∧
    BlockFragsOk hs' b := by
  obtain ⟨blk, hget, hkind, hsz, hbsz, _⟩ := hb
  have hlt : b < hs.blocks.size := (Array.getElem?_eq_some_iff.mp hget).1
  have hblkEq : hs.blocks[b] = blk := by
    have := Array.getElem?_eq_getElem hlt; rw [hget] at this; exact Option.some.inj this.symm
  have hlen : (Fe.Sonatina.H.Val.int 256 x).cells.length = 32 :=
    Fe.Sonatina.H.cells_length (.int 256 x) rfl
  have hfit : 0 + (Fe.Sonatina.H.Val.int 256 x).cells.length ≤ hs.blocks[b].bytes.size := by
    rw [hblkEq, hbsz, hlen]
  set hs' := hs.write (.at b 0) (Fe.Sonatina.H.Val.int 256 x).cells
  have hlt' : b < hs'.blocks.size := by simpa [hs', Fe.Sonatina.H.write_blocks_size] using hlt
  have hcellsAt : hs'.cellsAt b 0 32 = (Fe.Sonatina.H.Val.int 256 x).cells := by
    rw [Fe.Sonatina.H.cellsAt_eq hlt']
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
      have hcw := Fe.Sonatina.H.cell_write hs b 0 (Fe.Sonatina.H.Val.int 256 x).cells b i hlt hfit
      rw [ite_eq_left ⟨rfl, Nat.zero_le i⟩] at hcw
      simpa [hs', Nat.sub_zero, List.getElem?_eq_getElem hi2] using hcw
  have hwritten : ∀ c ∈ (Fe.Sonatina.H.Val.int 256 x).cells, MByte.written c = true := by
    intro c hc
    simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hcellsAt, List.all_eq_true]; exact hwritten
  · unfold Fe.Sonatina.H.State.load
    dsimp only
    rw [hcellsAt]
    have hmap : ((Fe.Sonatina.H.Val.int 256 x).cells.mapM fun c : MByte => c.val? hs'.addrOf) =
        some (Fe.Sonatina.H.wordBytes x).toList := by
      simp only [Fe.Sonatina.H.Val.cells]
      simpa using Fe.Sonatina.H.mapM_val?_map hs'.addrOf MByte.byte id (fun _ => rfl) (Fe.Sonatina.H.wordBytes x).toList
    have hfrags : Fe.Sonatina.H.fragsOf (Fe.Sonatina.H.Val.int 256 x).cells = none := by
      cases hfr : Fe.Sonatina.H.fragsOf (Fe.Sonatina.H.Val.int 256 x).cells with
      | none => rfl
      | some bo =>
        have hmem := Fe.Sonatina.H.fragsOf_some hfr
        have hmem0 : MByte.frag bo.1 bo.2 0 ∈ (Fe.Sonatina.H.Val.int 256 x).cells := by
          rw [hmem]; exact List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩
        simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hmem0
        obtain ⟨_, _, hcon⟩ := hmem0; cases hcon
    have hval : (uInt256OfByteArray ⟨(Fe.Sonatina.H.wordBytes x).toList.toArray⟩).toNat = x := by
      have hsub : (⟨(Fe.Sonatina.H.wordBytes x).toList.toArray⟩ : ByteArray) = Fe.Sonatina.H.wordBytes x := by
        rw [Fe.Link2.ba_toList_eq_data_toList]
      rw [hsub, uInt256OfByteArray_wordBytes x hx]
    rw [hmap, hfrags]
    simp only [hval, hx, ↓reduceIte]
  · intro blk' hget' c hc b' o' i hfrag
    have hget'' : hs'.blocks[b]? = some blk' := hget'
    rw [Fe.Sonatina.H.write_blocks_get?] at hget'
    simp only [↓reduceIte, hget, Option.map_some, Option.some.injEq] at hget'
    obtain ⟨idx, hidx, hci⟩ := Array.mem_iff_getElem.mp hc
    have hsz' : blk'.bytes.size = 32 := by
      have hws := Fe.Sonatina.H.write_bytes_size hs b 0 (Fe.Sonatina.H.Val.int 256 x).cells b
      change (hs'.blocks[b]?.map fun bk => bk.bytes.size) = (hs.blocks[b]?.map fun bk => bk.bytes.size) at hws
      rw [hget'', hget] at hws; simp only [Option.map_some, Option.some.injEq, hbsz] at hws; exact hws
    have hidxLt32 : idx < 32 := by omega
    have hcw := Fe.Sonatina.H.cell_write hs b 0 (Fe.Sonatina.H.Val.int 256 x).cells b idx hlt hfit
    rw [ite_eq_left ⟨rfl, Nat.zero_le idx⟩] at hcw
    have hcellEq : hs'.cell b idx = c := by
      simp [Fe.Sonatina.H.State.cell, hget'', Array.getElem?_eq_getElem hidx, hci]
    rw [hcellEq, Nat.sub_zero, List.getElem?_eq_getElem (by omega : idx < (Fe.Sonatina.H.Val.int 256 x).cells.length),
      Option.getD_some] at hcw
    have hmemC : c ∈ (Fe.Sonatina.H.Val.int 256 x).cells := by
      rw [hcw]; exact List.getElem_mem (by omega)
    simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hmemC
    obtain ⟨_, _, hEq⟩ := hmemC
    rw [hfrag] at hEq; cases hEq

/-- Allocate a fresh temporary single-word object cell + H object block, extending `G.objs`. -/
theorem StRel.allocSingleWordObj {G : W} {s : InterpState} {w : World} {hs : Fe.Sonatina.H.State}
    {addr : Nat} {fresh : List UInt8} {newTy : TypeId} (hrel : StRel G s w hs) (hfresh : fresh.length = 32) :
    let eTmp : ObjEntry := ⟨s.cells.size, hs.blocks.size, singleWordCls, singleWordTy⟩
    let G1 : W := { G with objs := eTmp :: G.objs }
    let s1 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push newTy }
    let hs1 : Fe.Sonatina.H.State := hs.allocObj 32 addr fresh
    StRel G1 s1 w hs1 ∧ G ≤ G1 ∧ CellsKeep s.cells.size s s1 G G1 := by
  intro eTmp G1 s1 hs1
  have hcells_lt : ∀ e ∈ G.objs, e.cell < s.cells.size := fun e he => by
    obtain ⟨x, hx, _⟩ := hrel.objs.cell e he
    exact (Array.getElem?_eq_some_iff.mp hx).1
  have hblks_lt : ∀ e ∈ G.objs, e.block < hs.blocks.size := fun e he => by
    obtain ⟨_, _, blk, hblk, _⟩ := hrel.objs.block e he
    have : e.block < hs.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1; exact this
  have hheap_lt : ∀ e ∈ G.heap, e.block < hs.blocks.size := fun e he => by
    obtain ⟨blk, hblk, _⟩ := hrel.heap.block e he
    have : e.block < hs.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1; exact this
  have hblk_old : ∀ b < hs.blocks.size, hs1.blocks[b]? = hs.blocks[b]? := fun b hb => by
    simp [hs1, Fe.Sonatina.H.allocObj_get?, Nat.ne_of_lt hb]
  have hcell_old : ∀ c < s.cells.size, s1.cells[c]? = s.cells[c]? := fun c hc => by
    simp [s1, Array.getElem?_push_lt hc]
  have hG1 : G ≤ G1 :=
    ⟨fun x hx => List.mem_cons_of_mem _ hx, fun _ h => h, fun _ h => h, rfl, rfl, Nat.le_refl _, rfl⟩
  have hk1 : CellsKeep s.cells.size s s1 G G1 :=
    ⟨by simp [s1], fun id hid _ => hcell_old id hid,
     fun e he hlt => by
       rcases List.mem_cons.mp he with rfl | he'
       · exact absurd hlt (Nat.lt_irrefl _)
       · exact ⟨e, he', rfl⟩,
     fun id hid x hx => ⟨x, by rw [hcell_old id hid]; exact hx⟩⟩
  have hcellsAt_old : ∀ b < hs.blocks.size, ∀ o len, hs1.cellsAt b o len = hs.cellsAt b o len := fun b hb o len => by
    have hb1 : b < hs1.blocks.size := by simp [hs1, Fe.Sonatina.H.allocObj_size]; omega
    rw [Fe.Sonatina.H.cellsAt_eq hb1, Fe.Sonatina.H.cellsAt_eq hb]
    simp only [Fe.Sonatina.H.State.cell, hblk_old b hb]
  have haddrOf_old : ∀ b < hs.blocks.size, hs1.addrOf b = hs.addrOf b := fun b hb => by
    simp [hs1, Fe.Sonatina.H.addrOf_allocObj, Nat.ne_of_lt hb]
  have hload_old : ∀ b < hs.blocks.size, BlockFragsOk hs b → ∀ o ty, hs1.load b o ty = hs.load b o ty := by
    intro b hb hfr o ty
    unfold Fe.Sonatina.H.State.load
    dsimp only
    rw [hcellsAt_old b hb o 32]
    have hcongr : ∀ c ∈ hs.cellsAt b o 32, c.val? hs1.addrOf = c.val? hs.addrOf := by
      intro c hc
      cases c with
      | byte _ | unw _ | poison => rfl
      | frag b' o' i =>
        rw [Fe.Sonatina.H.cellsAt_eq hb] at hc
        simp only [List.mem_map, List.mem_range] at hc
        obtain ⟨k, _, hck⟩ := hc
        cases hgb : hs.blocks[b]? with
        | none => exact absurd hgb (by simp [Array.getElem?_eq_getElem hb])
        | some blk =>
          simp only [Fe.Sonatina.H.State.cell, hgb] at hck
          simp only [Option.map_some, Option.getD_some, Array.getD_eq_getD_getElem?] at hck
          cases hgo : blk.bytes[o + k]? with
          | none => rw [hgo] at hck; cases hck
          | some c' =>
            rw [hgo] at hck; simp only [Option.getD_some] at hck
            subst hck
            have hb'lt : b' < hs.blocks.size := hfr blk hgb _ (Array.mem_of_getElem? hgo) b' o' i rfl
            dsimp only [MByte.val?]; rw [haddrOf_old b' hb'lt]
    have hmapEq : ∀ l : List MByte, (∀ c ∈ l, c.val? hs1.addrOf = c.val? hs.addrOf) →
        l.mapM (fun c : MByte => c.val? hs1.addrOf) = l.mapM (fun c : MByte => c.val? hs.addrOf) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons c cs ih =>
        intro h
        simp only [List.mapM_cons, h c (List.mem_cons_self ..)]
        cases c.val? hs.addrOf with
        | none => rfl
        | some v => simp [ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    rw [hmapEq _ hcongr]
  have hloadTy_old : ∀ b < hs.blocks.size, BlockFragsOk hs b → ∀ fuel o ty,
      hs1.loadTy G.structs b fuel o ty = hs.loadTy G.structs b fuel o ty :=
    fun b hb hfr => loadTy_congr (hload_old b hb hfr)
  have hloadV_old : ∀ b < hs.blocks.size, BlockFragsOk hs b → ∀ fuel o ty,
      hs1.loadV G.structs b fuel o ty = hs.loadV G.structs b fuel o ty :=
    fun b hb hfr => loadV_congr (hcellsAt_old b hb) (hload_old b hb hfr)
  have hstRel : StRel G1 s1 w hs1 :=
    { world := hrel.world
      objs :=
        { inj := List.pairwise_cons.mpr ⟨fun e' he' => ⟨Nat.ne_of_gt (hcells_lt e' he'), Nat.ne_of_gt (hblks_lt e' he')⟩,
            hrel.objs.inj⟩
          cellFree := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact singleWord_cellFree
            · exact hrel.objs.cellFree e he'
          tyMatch := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact singleWord_tyMatch G.structs
            · exact hrel.objs.tyMatch e he'
          frags := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · intro blk hget c hc b' o' i hfrag
              simp only [hs1, eTmp, Fe.Sonatina.H.allocObj_get?, ↓reduceIte, Option.some.injEq] at hget
              subst hget
              have hcL : c ∈ (fresh.map MByte.unw) := by simpa using hc
              simp only [List.mem_map] at hcL
              obtain ⟨_, _, hEq⟩ := hcL
              rw [hfrag] at hEq; cases hEq
            · intro blk hget c hc b' o' i hfrag
              have hlt := hblks_lt e he'
              rw [hblk_old e.block hlt] at hget
              have hb' := hrel.objs.frags e he' blk hget c hc b' o' i hfrag
              simp only [hs1, Fe.Sonatina.H.allocObj_size]; omega
          block := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · exact ⟨32, singleWord_sizeOf G.structs, { addr := addr, kind := .obj, size := 32, bytes := (fresh.map MByte.unw).toArray }, by simp [hs1, eTmp, Fe.Sonatina.H.allocObj_get?], rfl, rfl, by simp [hfresh], by decide⟩
            · obtain ⟨n, hn, blk, hget, hk, hsz, hbsz, hlt256⟩ := hrel.objs.block e he'
              exact ⟨n, hn, blk, by rw [hblk_old e.block (hblks_lt e he')]; exact hget, hk, hsz, hbsz, hlt256⟩
          cell := fun e he => by
            rcases List.mem_cons.mp he with rfl | he'
            · refine ⟨none, by simp [s1, eTmp], fun n hn => ?_⟩
              rw [singleWord_sizeOf] at hn; cases hn
              have hltNew : eTmp.block < hs1.blocks.size := by simp [hs1, eTmp, Fe.Sonatina.H.allocObj_size]
              rw [Fe.Sonatina.H.cellsAt_eq hltNew, List.all_eq_true]
              intro c hc
              simp only [List.mem_map, List.mem_range] at hc
              obtain ⟨k, hk, rfl⟩ := hc
              simp only [Fe.Sonatina.H.State.cell, hs1, eTmp, Fe.Sonatina.H.allocObj_get?, ↓reduceIte,
                Nat.zero_add]
              have hk' : k < (fresh.map MByte.unw).toArray.size := by simp [hfresh]; omega
              simp [Array.getElem?_eq_getElem hk']
            · obtain ⟨x, hx, hrest⟩ := hrel.objs.cell e he'
              refine ⟨x, by rw [hcell_old e.cell (hcells_lt e he')]; exact hx, ?_⟩
              have hlt := hblks_lt e he'
              have hfr := hrel.objs.frags e he'
              cases x with
              | none =>
                intro n hn; rw [hcellsAt_old e.block hlt 0 n]; exact hrest n hn
              | some v =>
                obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
                refine ⟨n, hv, hn, by rw [hcellsAt_old e.block hlt 0 n]; exact hall, ?_,
                  ValRel.mono hG1 hk1 _ hvr⟩
                unfold LoadAt at hld ⊢
                simp only [G1]
                by_cases hht : Fe.Sonatina.H.Ty.hType G.structs Fe.Sonatina.H.sizeFuel e.ty = true
                · simp only [hht, ↓reduceIte] at hld ⊢
                  cases hsz : Fe.Sonatina.H.sizeOf G.structs Fe.Sonatina.H.sizeFuel e.ty with
                  | none => simp [hsz] at hld
                  | some sz =>
                    cases sz with
                    | zero => simpa [hsz] using hld
                    | succ m =>
                      simp only [hsz] at hld ⊢
                      obtain ⟨mm, hmm⟩ := hld
                      exact ⟨mm, by rw [hloadTy_old e.block hlt hfr]; exact hmm⟩
                · simp only [hht, Bool.false_eq_true, ↓reduceIte] at hld ⊢
                  by_cases hvt : Fe.Sonatina.H.Ty.vType G.structs Fe.Sonatina.H.sizeFuel e.ty = true
                  · simp only [hvt, ↓reduceIte] at hld ⊢
                    obtain ⟨mm, hmm⟩ := hld
                    exact ⟨mm, by rw [hloadV_old e.block hlt hfr]; exact hmm⟩
                  · simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hld }
      heap :=
        { block := fun e he => by
            obtain ⟨blk, hget, hk, hsz, hbsz⟩ := hrel.heap.block e he
            exact ⟨blk, by rw [hblk_old e.block (hheap_lt e he)]; exact hget, hk, hsz, hbsz⟩
          inj := hrel.heap.inj
          disj := hrel.heap.disj
          inMem := hrel.heap.inMem
          bytes := fun e he o ho hwr => by
            obtain ⟨blk, hget, hbo⟩ := hrel.heap.bytes e he o ho hwr
            exact ⟨blk, by rw [hblk_old e.block (hheap_lt e he)]; exact hget, hbo⟩
          size := hrel.heap.size
          memGe := hrel.heap.memGe
          memLt := hrel.heap.memLt }
      writtenLt := fun b lo hi hm => by
        have hlt := hrel.writtenLt b lo hi hm
        simp only [hs1, Fe.Sonatina.H.allocObj_size]; omega
      objWritten := fun b lo hi hm his => by
        have hlt := hrel.writtenLt b lo hi hm
        rw [hcellsAt_old b hlt]
        apply hrel.objWritten b lo hi hm
        obtain ⟨blk, hget, hk⟩ := his
        rw [hblk_old b hlt] at hget
        exact ⟨blk, hget, hk⟩
      req := hrel.req
      sum := hrel.sum }
  exact ⟨hstRel, hG1, hk1⟩

/-- Write a 256-bit word `x < 2^256` to a tracked single-word object cell + H object block, preserving `StRel`. -/
theorem StRel.writeSingleWordObj {G : W} {s : InterpState} {w : World} {hs : Fe.Sonatina.H.State}
    {eTmp : ObjEntry} {x : Nat}
    (hrel : StRel G s w hs) (he : eTmp ∈ G.objs)
    (hcls : eTmp.cls = singleWordCls) (hty : eTmp.ty = singleWordTy) (hx : x < 2 ^ 256) :
    let s' := s.setCell eTmp.cell (.agg #[.int x])
    let hs' := hs.write (.at eTmp.block 0) (Fe.Sonatina.H.Val.int 256 x).cells
    StRel G s' w hs' ∧ s'.cells.size = s.cells.size ∧
    (∀ id, id ≠ eTmp.cell → s'.cells[id]? = s.cells[id]?) := by
  intro s' hs'
  obtain ⟨_, hcTmp, _⟩ := hrel.objs.cell eTmp he
  have hcLt : eTmp.cell < s.cells.size := (Array.getElem?_eq_some_iff.mp hcTmp).1
  obtain ⟨nTmp, hnTmp, hblkTmp⟩ := hrel.objs.block eTmp he
  rw [hty, singleWord_sizeOf] at hnTmp; cases hnTmp
  obtain ⟨hwrTmp, hldTmp, hfrTmp⟩ := load_after_write_word hblkTmp hx
  have hblk_ne : ∀ b', b' ≠ eTmp.block → hs'.blocks[b']? = hs.blocks[b']? := fun b' hne => by
    simp [hs', Fe.Sonatina.H.write_blocks_get?, hne]
  have haddrOf_eq : hs'.addrOf = hs.addrOf := Fe.Sonatina.H.addrOf_write hs (.at eTmp.block 0) _
  have hcellsAt_ne : ∀ b', b' ≠ eTmp.block → ∀ o len, hs'.cellsAt b' o len = hs.cellsAt b' o len := fun b' hne o len => by
    simp only [Fe.Sonatina.H.State.cellsAt, hblk_ne b' hne]
  have hload_ne : ∀ b', b' ≠ eTmp.block → ∀ o ty, hs'.load b' o ty = hs.load b' o ty := fun b' hne o ty => by
    unfold Fe.Sonatina.H.State.load
    rw [hcellsAt_ne b' hne, haddrOf_eq]
  have hloadTy_ne : ∀ b', b' ≠ eTmp.block → ∀ fuel o ty,
      hs'.loadTy G.structs b' fuel o ty = hs.loadTy G.structs b' fuel o ty :=
    fun b' hne => loadTy_congr (hload_ne b' hne)
  have hloadV_ne : ∀ b', b' ≠ eTmp.block → ∀ fuel o ty,
      hs'.loadV G.structs b' fuel o ty = hs.loadV G.structs b' fuel o ty :=
    fun b' hne => loadV_congr (hcellsAt_ne b' hne) (hload_ne b' hne)
  have he_inj : ∀ e ∈ G.objs, e ≠ eTmp → e.cell ≠ eTmp.cell ∧ e.block ≠ eTmp.block :=
    fun e he' hne => pairwise_ne_of_mem (R := fun a b : ObjEntry => a.cell ≠ b.cell ∧ a.block ≠ b.block) hrel.objs.inj (fun _ _ h => ⟨h.1.symm, h.2.symm⟩) he' he hne
  have hheap_ne : ∀ e ∈ G.heap, e.block ≠ eTmp.block := by
    intro e he' heq
    obtain ⟨blk1, hget1, hk1, _⟩ := hrel.heap.block e he'
    obtain ⟨blk2, hget2, hk2, _⟩ := hblkTmp
    rw [heq, hget2] at hget1; cases hget1; rw [hk2] at hk1; cases hk1
  have hstRel : StRel G s' w hs' :=
    { world := hrel.world
      objs :=
        { inj := hrel.objs.inj
          cellFree := hrel.objs.cellFree
          tyMatch := hrel.objs.tyMatch
          frags := fun e he' => by
            by_cases hEq : e = eTmp
            · subst hEq; exact hfrTmp
            · intro blk hget c hc b' o' i hfrag
              have hne := (he_inj e he' hEq).2
              rw [hblk_ne e.block hne] at hget
              have hb' := hrel.objs.frags e he' blk hget c hc b' o' i hfrag
              simpa [hs', Fe.Sonatina.H.write_blocks_size] using hb'
          block := fun e he' => by
            by_cases hEq : e = eTmp
            · subst hEq
              obtain ⟨blk, hget, hk, hsz, hbsz, hlt256⟩ := hblkTmp
              have hget' : ∃ blk', hs'.blocks[e.block]? = some blk' ∧ blk'.kind = blk.kind ∧ blk'.size = blk.size := by
                rw [Fe.Sonatina.H.write_blocks_get?]; simp only [↓reduceIte, hget, Option.map_some]; exact ⟨_, rfl, rfl, rfl⟩
              obtain ⟨blk', hgb', hkb', hszb'⟩ := hget'
              have hbsz' : blk'.bytes.size = 32 := by
                have hws := Fe.Sonatina.H.write_bytes_size hs e.block 0 (Fe.Sonatina.H.Val.int 256 x).cells e.block
                change (hs'.blocks[e.block]?.map fun bk => bk.bytes.size) = (hs.blocks[e.block]?.map fun bk => bk.bytes.size) at hws
                rw [hgb', hget] at hws; simp only [Option.map_some, Option.some.injEq, hbsz] at hws; exact hws
              exact ⟨32, by rw [hty]; exact singleWord_sizeOf G.structs, blk', hgb', hkb'.trans hk, hszb'.trans hsz, hbsz', hlt256⟩
            · obtain ⟨n, hn, blk, hget, hk, hsz, hbsz, hlt256⟩ := hrel.objs.block e he'
              exact ⟨n, hn, blk, by rw [hblk_ne e.block (he_inj e he' hEq).2]; exact hget, hk, hsz, hbsz, hlt256⟩
          cell := fun e he' => by
            by_cases hEq : e = eTmp
            · subst hEq
              refine ⟨some (.agg #[.int x]), by simpa [s'] using setCell_self hcLt, ?_⟩
              refine ⟨32, .agg [.int 256 x], by rw [hty]; exact singleWord_sizeOf G.structs, hwrTmp, ?_, ?_⟩
              · unfold LoadAt
                simp only [hty, singleWord_hType G.structs, ↓reduceIte, singleWord_sizeOf]
                refine ⟨32, ?_⟩
                simp [singleWordTy, Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.State.loadTy,
                  Fe.Sonatina.Ty.fieldTys, List.replicate, Bind.bind, Option.bind, Pure.pure, hs', hldTmp]
              · rw [hcls]
                dsimp only [ValRel, FieldsRel]
                refine ⟨⟨rfl, ?_, by decide, ?_⟩, trivial⟩
                · simp only [Sem.IntTy.pattern]; rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx)]; rfl
                · simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte,
                    decide_eq_true_eq]
                  omega
            · obtain ⟨hneC, hneB⟩ := he_inj e he' hEq
              obtain ⟨cx, hcx, hrest⟩ := hrel.objs.cell e he'
              refine ⟨cx, by rw [setCell_ne hneC]; exact hcx, ?_⟩
              cases cx with
              | none => intro n hn; rw [hcellsAt_ne e.block hneB]; exact hrest n hn
              | some v =>
                obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
                refine ⟨n, hv, hn, by rw [hcellsAt_ne e.block hneB]; exact hall, ?_,
                  ValRel.cells e.cls (hrel.objs.cellFree e he') hvr⟩
                unfold LoadAt at hld ⊢
                by_cases hht : Fe.Sonatina.H.Ty.hType G.structs Fe.Sonatina.H.sizeFuel e.ty = true
                · simp only [hht, ↓reduceIte] at hld ⊢
                  cases hsz : Fe.Sonatina.H.sizeOf G.structs Fe.Sonatina.H.sizeFuel e.ty with
                  | none => simp [hsz] at hld
                  | some sz =>
                    cases sz with
                    | zero => simpa [hsz] using hld
                    | succ m =>
                      simp only [hsz] at hld ⊢
                      obtain ⟨mm, hmm⟩ := hld
                      exact ⟨mm, by rw [hloadTy_ne e.block hneB]; exact hmm⟩
                · simp only [hht, Bool.false_eq_true, ↓reduceIte] at hld ⊢
                  by_cases hvt : Fe.Sonatina.H.Ty.vType G.structs Fe.Sonatina.H.sizeFuel e.ty = true
                  · simp only [hvt, ↓reduceIte] at hld ⊢
                    obtain ⟨mm, hmm⟩ := hld
                    exact ⟨mm, by rw [hloadV_ne e.block hneB]; exact hmm⟩
                  · simp only [hvt, Bool.false_eq_true, ↓reduceIte] at hld }
      heap :=
        { block := fun e he' => by
            obtain ⟨blk, hget, hk, hsz, hbsz⟩ := hrel.heap.block e he'
            exact ⟨blk, by rw [hblk_ne e.block (hheap_ne e he')]; exact hget, hk, hsz, hbsz⟩
          inj := hrel.heap.inj
          disj := hrel.heap.disj
          inMem := hrel.heap.inMem
          bytes := fun e he' o ho hwr => by
            obtain ⟨blk, hget, hbo⟩ := hrel.heap.bytes e he' o ho hwr
            exact ⟨blk, by rw [hblk_ne e.block (hheap_ne e he')]; exact hget, hbo⟩
          size := hrel.heap.size
          memGe := hrel.heap.memGe
          memLt := hrel.heap.memLt }
      writtenLt := fun b lo hi hm => by
        simpa [hs', Fe.Sonatina.H.write_blocks_size] using hrel.writtenLt b lo hi hm
      objWritten := fun b lo hi hm his => by
        by_cases hbEq : b = eTmp.block
        · subst hbEq
          obtain ⟨blk, hget, hk, hsz, hbsz, _⟩ := hblkTmp
          have hltB : eTmp.block < hs.blocks.size := (Array.getElem?_eq_some_iff.mp hget).1
          have hltB' : eTmp.block < hs'.blocks.size := by simpa [hs', Fe.Sonatina.H.write_blocks_size] using hltB
          have hblkEq : hs.blocks[eTmp.block] = blk := by
            have := Array.getElem?_eq_getElem hltB; rw [hget] at this; exact Option.some.inj this.symm
          have hlen : (Fe.Sonatina.H.Val.int 256 x).cells.length = 32 := Fe.Sonatina.H.cells_length (.int 256 x) rfl
          have hfit : 0 + (Fe.Sonatina.H.Val.int 256 x).cells.length ≤ hs.blocks[eTmp.block].bytes.size := by
            rw [hblkEq, hbsz, hlen]
          have hwr0 := hrel.objWritten eTmp.block lo hi hm ⟨blk, hget, hk⟩
          rw [Fe.Sonatina.H.cellsAt_eq hltB, List.all_eq_true] at hwr0
          rw [Fe.Sonatina.H.cellsAt_eq hltB', List.all_eq_true]
          intro c hc
          simp only [List.mem_map, List.mem_range] at hc
          obtain ⟨k, hkLt, rfl⟩ := hc
          have hcw := Fe.Sonatina.H.cell_write hs eTmp.block 0 (Fe.Sonatina.H.Val.int 256 x).cells eTmp.block (lo + k) hltB hfit
          simp only [and_true, Nat.zero_le, ↓reduceIte] at hcw
          rw [hcw, Nat.sub_zero]
          by_cases hlt32 : lo + k < 32
          · rw [List.getElem?_eq_getElem (by omega : lo + k < (Fe.Sonatina.H.Val.int 256 x).cells.length), Option.getD_some]
            have hmem : (Fe.Sonatina.H.Val.int 256 x).cells[lo + k]'(by omega) ∈ (Fe.Sonatina.H.Val.int 256 x).cells :=
              List.getElem_mem (by omega)
            have hwrAll : ∀ c ∈ (Fe.Sonatina.H.Val.int 256 x).cells, MByte.written c = true := fun c hc => by
              simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hc; obtain ⟨_, _, rfl⟩ := hc; rfl
            exact hwrAll _ hmem
          · rw [List.getElem?_eq_none (by omega), Option.getD_none]
            exact hwr0 _ (by simp only [List.mem_map, List.mem_range]; exact ⟨k, hkLt, rfl⟩)
        · rw [hcellsAt_ne b hbEq]
          apply hrel.objWritten b lo hi hm
          obtain ⟨blk, hget, hk⟩ := his
          rw [hblk_ne b hbEq] at hget
          exact ⟨blk, hget, hk⟩
      req := by simpa [hs', Fe.Sonatina.H.State.write] using hrel.req
      sum := by simpa [hs', Fe.Sonatina.H.State.write] using hrel.sum }
  exact ⟨hstRel, setCell_size s eTmp.cell _, fun id hne => setCell_ne hne⟩

/-- Load a 256-bit word from a tracked single-word object cell + H object block. -/
theorem StRel.loadSingleWordObj {G : W} {s : InterpState} {w : World} {hs : Fe.Sonatina.H.State}
    {eTmp : ObjEntry} {cur : Int}
    (hrel : StRel G s w hs) (he : eTmp ∈ G.objs)
    (hcls : eTmp.cls = singleWordCls) (hty : eTmp.ty = singleWordTy)
    (hc : s.cells[eTmp.cell]? = some (some (.agg #[.int cur]))) :
    0 ≤ cur ∧ cur < 2 ^ 256 ∧
    (hs.cellsAt eTmp.block 0 32).all MByte.written = true ∧
    hs.range (.ptr eTmp.block 0) 32 = some (.at eTmp.block 0) ∧
    hs.load eTmp.block 0 (.int 256) = some (.int 256 cur.toNat) := by
  obtain ⟨cx, hcx, hrest⟩ := hrel.objs.cell eTmp he
  rw [hc] at hcx; cases hcx
  obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
  rw [hty, singleWord_sizeOf] at hn; cases hn
  rw [hcls] at hvr
  cases hv with
  | agg hvs =>
    cases hvs with
    | nil => simp [ValRel, FieldsRel] at hvr
    | cons hv0 hvs' =>
      cases hvs' with
      | cons _ _ => simp [ValRel, FieldsRel] at hvr
      | nil =>
        cases hv0 with
        | int b x =>
          simp only [ValRel, FieldsRel] at hvr
          obtain ⟨⟨rfl, hx, _, hfits⟩, _⟩ := hvr
          have hbounds : 0 ≤ cur ∧ cur < 2 ^ 256 := by
            simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq] at hfits
            omega
          have hxEq : x = cur.toNat := by
            rw [hx]
            simp only [Sem.IntTy.pattern]
            omega
          unfold LoadAt at hld
          simp only [hty, singleWord_hType G.structs, ↓reduceIte, singleWord_sizeOf] at hld
          obtain ⟨m, hm⟩ := hld
          have hltEq : hs.loadTy G.structs eTmp.block Fe.Sonatina.H.sizeFuel 0 singleWordTy =
              (hs.load eTmp.block 0 (.int 256)).map (fun lv => (.agg [lv], 32)) := by
            simp only [singleWordTy, Fe.Sonatina.H.sizeFuel, Fe.Sonatina.H.State.loadTy,
              Fe.Sonatina.Ty.fieldTys, List.replicate, List.foldlM_cons, List.foldlM_nil,
              Nat.add_zero, Bind.bind, Option.bind, Pure.pure]
            cases hs.load eTmp.block 0 (.int 256) <;> rfl
          rw [hltEq] at hm
          cases hload : hs.load eTmp.block 0 (.int 256) with
          | none => simp [hload] at hm
          | some lv =>
            simp only [hload, Option.map_some, Option.some.injEq, Prod.mk.injEq,
              Fe.Sonatina.H.Val.agg.injEq, List.cons.injEq, and_true] at hm
            obtain ⟨hlv, _⟩ := hm
            subst hlv
            obtain ⟨n2, hn2, blk, hget, _, hsz, _, _⟩ := hrel.objs.block eTmp he
            rw [hty, singleWord_sizeOf] at hn2; cases hn2
            have hrange : hs.range (.ptr eTmp.block 0) 32 = some (.at eTmp.block 0) := by
              simp [Fe.Sonatina.H.State.range, hget, hsz]
            exact ⟨hbounds.1, hbounds.2, hall, hrange, by rw [hxEq]⟩
        | _ => simp [ValRel, FieldsRel] at hvr
  | _ => simp [ValRel] at hvr

/-! ### Section 3: Small SpecIR & Bitwise Helpers -/

private theorem sconstU256?_evalExpr {P : Program} {host : Fe.Host.Host Env World}
    {fr : Frame} {c : SConst} {k : Nat} (h : sconstU256? P c = some k) :
    (evalExpr P host fr (.const c) : InterpM Env World (Value × Frame)) = pure (.int k, fr) := by
  have hgo : ∀ ty (lit : Fe.IR.IntLit), Fe.Link2.Events.isIntTy P ty 256 false = true →
      0 ≤ lit.val → lit.val < (2 ^ 256 : Int) →
      (constValue P host (.int ty lit) : InterpM Env World Value) = pure (.int lit.val.toNat) := by
    intro ty lit hty hnn hlt
    unfold Fe.Link2.Events.isIntTy Fe.Link2.isIntTy at hty
    cases ht : P.types[ty]? with
    | none => simp [ht] at hty
    | some info =>
      rw [ht] at hty; simp only [beq_iff_eq] at hty
      have hit : intTy? P ty = some ⟨256, false⟩ := by cases info; simp_all [intTy?]
      have hfits : (Fe.Sem.IntTy.mk 256 false).fits lit.val = true := by
        simp only [Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max, Bool.false_eq_true,
          ↓reduceIte, decide_eq_true_eq]
        omega
      rw [constValue_int P host hit hfits, Int.toNat_of_nonneg hnn]
  cases c with
  | value cv =>
    cases cv with
    | int ty lit =>
      unfold sconstU256? at h; dsimp only at h
      split at h; swap; · cases h
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases h
      simp only [evalExpr, hgo ty lit hcond.1.1 hcond.1.2 hcond.2]; rfl
    | _ => simp [sconstU256?] at h
  | ref _ _ cv =>
    cases cv with
    | none => simp [sconstU256?] at h
    | some cv =>
    cases cv with
    | int ty lit =>
      unfold sconstU256? at h; dsimp only at h
      split at h; swap; · cases h
      rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases h
      simp only [evalExpr, hgo ty lit hcond.1.1 hcond.1.2 hcond.2]; rfl
    | _ => simp [sconstU256?] at h
  | _ => simp [sconstU256?] at h

private theorem valIsU256_intTy {P : Program} {b : Body} {v : ValueId}
    (h : valIsU256 P b v = true) :
    ∃ vi, b.values[v]? = some vi ∧ intTy? P vi.ty = some ⟨256, false⟩ := by
  unfold valIsU256 at h
  cases hvi : b.values[v]? with
  | none => simp [hvi] at h
  | some vi =>
    rw [hvi] at h
    exact ⟨vi, rfl, by unfold Fe.Link2.Events.isIntTy Fe.Link2.isIntTy at h; cases ht : P.types[vi.ty]? with | none => simp [ht] at h | some info => cases info with | mk _ knd _ _ _ _ _ _ _ => cases hk : knd <;> simp [ht, hk] at h; rcases h with ⟨rfl, rfl⟩; simp [intTy?, ht, hk]⟩

private theorem isSingleU256StructN_spec {P : Program} {ty : TypeId}
    (h : isSingleU256StructN P ty = true) :
    ∃ info f0, P.types[ty]? = some info ∧ info.kind = .struct #[f0] ∧
      Fe.Link2.Events.isIntTy P f0.ty 256 false = true := by
  unfold isSingleU256StructN at h
  cases ht : P.types[ty]? with
  | none => simp [ht] at h
  | some info =>
    rw [ht] at h
    cases hk : info.kind <;> simp [hk] at h
    case struct fs =>
      rcases fs with ⟨l⟩
      cases l with
      | nil => cases h
      | cons f0 rest =>
        cases rest with
        | cons _ _ => cases h
        | nil => exact ⟨info, f0, rfl, hk, h⟩

private theorem isIntTy_spec {P : Program} {ty : TypeId} {bits : Nat} {sg : Bool}
    (h : Fe.Link2.Events.isIntTy P ty bits sg = true) :
    ∃ info, P.types[ty]? = some info ∧ info.kind = .int bits sg := by
  unfold Fe.Link2.Events.isIntTy Fe.Link2.isIntTy at h
  cases ht : P.types[ty]? with
  | none => simp [ht] at h
  | some info =>
    rw [ht] at h; simp only [beq_iff_eq] at h
    exact ⟨info, rfl, h⟩

private theorem step_define_constU256 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {c : SConst} {k : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.const c)⟩)
    (hc : sconstU256? P c = some k) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int k)).succ :: rest⟩ s w :=
  .single (step_define_const hat (sconstU256?_evalExpr hc) hv)

private theorem step_define_unit {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.const (.value .unit))⟩) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v .unit).succ :: rest⟩ s w :=
  .single (step_define_const hat (by simp [evalExpr, constValue]; rfl) hv)

private theorem step_define_fwd {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {op : Operand} {val : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.forward op)⟩)
    (hop : fr.env[op.value]? = some (some val)) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v val).succ :: rest⟩ s w :=
  .single (step_define_forward hat hop hv)

private theorem step_define_aggMake1 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {ty : TypeId} {op : Operand} {val : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.aggregateMake ty #[op])⟩)
    (hop : fr.env[op.value]? = some (some val)) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.agg #[val])).succ :: rest⟩ s w := by
  have hexpr : Fold.exprP P fr.body (Fold.valP fr) (.aggregateMake ty #[op]) = some (.agg #[val]) := by
    simp [Fold.exprP, Fold.valP, hop]
  exact .single (Fold.stepTo_exprP hat rfl (fun _ _ h => Fold.valP_some h) hexpr hv)

private theorem step_define_eqFalse {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {oL oR : Operand} {a c : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.comp .eq) oL oR)⟩)
    (hty : valIsU256 P fr.body oL.value = true)
    (hL : fr.env[oL.value]? = some (some (.int a)))
    (hR : fr.env[oR.value]? = some (some (.int c)))
    (hne : a ≠ c) (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.bool false)).succ :: rest⟩ s w := by
  obtain ⟨vi, hvi, _⟩ := valIsU256_intTy hty
  have hneI : ((a : Int) == (c : Int)) = false := by simp only [beq_eq_false_iff_ne]; omega
  have hexpr : Fold.exprP P fr.body (Fold.valP fr) (.binary (.comp .eq) oL oR) = some (.bool false) := by
    simp [Fold.exprP, hvi, Fold.valP, hL, hR, Fold.binaryP, Sem.IntTy.compare, show (a : Int) ≠ (c : Int) by omega]
  exact .single (Fold.stepTo_exprP hat rfl (fun _ _ h => Fold.valP_some h) hexpr hv)

private theorem step_define_binU256 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {op : BinOp} {bop : Fe.Sonatina.BinOp}
    {oL oR : Operand} {a c : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary op oL oR)⟩)
    (hbin : binIs false op bop = true)
    (hty : valIsU256 P fr.body oL.value = true)
    (ha : a < 2 ^ 256) (hc : c < 2 ^ 256)
    (hL : fr.env[oL.value]? = some (some (.int a)))
    (hR : fr.env[oR.value]? = some (some (.int c)))
    (hv : v < fr.env.size) :
    let res := if binSwapped op then bop.eval 256 c a else bop.eval 256 a c
    res < 2 ^ 256 ∧
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int res)).succ :: rest⟩ s w := by
  obtain ⟨vi, hvi, hit⟩ := valIsU256_intTy hty
  have hfa : (Sem.IntTy.mk 256 false).fits (a : Int) = true := by
    simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    omega
  obtain ⟨z, harith, hfz, hpat⟩ := binIs_eval hbin (by omega) hfa (c := (c : Int))
  have hpa : (Sem.IntTy.mk 256 false).pattern (a : Int) = a := by simp only [Sem.IntTy.pattern]; omega
  have hpc : (Sem.IntTy.mk 256 false).pattern (c : Int) = c := by simp only [Sem.IntTy.pattern]; omega
  have hzBounds : 0 ≤ z ∧ z < (2 ^ 256 : Int) := by
    simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hfz
    omega
  have hpz : (Sem.IntTy.mk 256 false).pattern z = z.toNat := by simp only [Sem.IntTy.pattern]; omega
  rw [hpa, hpc, hpz] at hpat
  have hresEq : ((if binSwapped op then bop.eval 256 c a else bop.eval 256 a c : Nat) : Int) = z := by
    rw [hpat]; exact Int.toNat_of_nonneg hzBounds.1
  have hresLt : (if binSwapped op then bop.eval 256 c a else bop.eval 256 a c) < 2 ^ 256 := by
    rw [hpat]; omega
  refine ⟨hresLt, ?_⟩
  let resNat : Nat := if binSwapped op then bop.eval 256 c a else bop.eval 256 a c
  have hbp : Fold.binaryP P vi.ty op (.int a) (.int c) = some (.int (resNat : Int)) := by
    have hneComp : ∀ c', op ≠ .comp c' := fun c' heq => by subst heq; simp [binIs] at hbin
    cases op with
    | comp c' => exact absurd rfl (hneComp c')
    | add _ | sub _ | mul _ | div | rem | pow _ | shl | shr | bitAnd | bitOr | bitXor =>
      simp only [Fold.binaryP, hit, Bind.bind, Option.bind, Pure.pure, harith, Fold.opP]
      exact congrArg (fun t => some (Value.int t)) hresEq.symm
  have hexpr : Fold.exprP P fr.body (Fold.valP fr) (.binary op oL oR) = some (.int (resNat : Int)) := by
    simp [Fold.exprP, hvi, Fold.valP, hL, hR, hbp]
  exact .single (Fold.stepTo_exprP hat rfl (fun _ _ h => Fold.valP_some h) hexpr hv)

private theorem step_define_bitNot256 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {op : Operand} {x : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.unary .bitNot op)⟩)
    (hty : valIsU256 P fr.body op.value = true)
    (hx : x < 2 ^ 256)
    (hX : fr.env[op.value]? = some (some (.int x)))
    (hv : v < fr.env.size) :
    let res : Nat := (2 ^ 256 - 1) - x
    res < 2 ^ 256 ∧
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int res)).succ :: rest⟩ s w := by
  obtain ⟨vi, hvi, hit⟩ := valIsU256_intTy hty
  refine ⟨by omega, ?_⟩
  have hnot : (Sem.IntTy.mk 256 false).bitNot (x : Int) = Int.ofNat ((2 ^ 256 - 1) - x) := by
    let y : Nat := (2 ^ 256 - 1) - x
    have hyLt : y < 2 ^ 256 := by dsimp [y]; omega
    have hy : (y : Int) = ((2 ^ 256 : Nat) : Int) - 1 - (x : Int) := by dsimp [y]; omega
    have hmod : (y : Int) % ((2 ^ 256 : Nat) : Int) = (-(x : Int) - 1) % ((2 ^ 256 : Nat) : Int) := by
      have hc1 : (y : Int) = ((2 ^ 256 : Nat) : Int) * 1 + (-(x : Int) - 1) := by omega
      rw [hc1, Int.mul_add_emod_self_left]
    have hltI : (y : Int) < ((2 ^ 256 : Nat) : Int) := by omega
    have hnnI : 0 ≤ (y : Int) := Int.natCast_nonneg _
    have heqMod : (-(x : Int) - 1) % ((2 ^ 256 : Nat) : Int) = (y : Int) := by
      rw [← hmod, Int.emod_eq_of_lt hnnI hltI]
    simp only [Sem.IntTy.bitNot, Sem.IntTy.wrap, Sem.IntTy.ofPattern, Sem.IntTy.pattern,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, heqMod, Int.toNat_natCast, Nat.mod_eq_of_lt hyLt]
    rfl
  have hexpr : Fold.exprP P fr.body (Fold.valP fr) (.unary .bitNot op) =
      some (.int (Int.ofNat ((2 ^ 256 - 1) - x))) := by
    simp [Fold.exprP, hvi, Fold.valP, hX, Fold.unaryP, hit, hnot]
  exact .single (Fold.stepTo_exprP hat rfl (fun _ _ h => Fold.valP_some h) hexpr hv)

private theorem step_define_borrowRoot0 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v cid : Nat} {pty : TypeId} {info : RootInfo}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.borrow ⟨.root 0, #[], pty⟩ .«mut» none)⟩)
    (hk : fr.body.roots[0]? = some info) (hr : fr.roots[0]? = some (some (.cell cid [])))
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell cid []))).succ :: rest⟩ s w := by
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell cid []) info.ty [] (.borrow v pty true)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, placeBase, hk, expectSome_some, pure_bind, hr, pinRef]
    rfl
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell cid []) info.ty [] (.borrow v pty true)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v (.ref (.cell cid []))] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
      packedLane?, wholeRef]
    rfl
  exact .step h1 (.step h2 (.single (stepTo_define P host I hat.flags hat.block hat.stmt rfl hv)))

private theorem steps_storeCapField0 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid cid : Nat} {pty : TypeId} {op : Operand}
    {vInfo : ValueInfo} {tInfo sInfo : TypeInfo} {f0 : FieldInfo} {kCap : CapabilityKind} {wordTy : TypeId}
    {oldV newV : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .store ⟨.capabilityTarget 0, #[.field 0], pty⟩ op⟩)
    (hv0 : fr.body.values[0]? = some vInfo)
    (ht0 : P.types[vInfo.ty]? = some tInfo)
    (hk0 : tInfo.kind = .capability kCap wordTy)
    (hfr0 : fr.env[0]? = some (some (.ref (.cell cid []))))
    (hws : P.types[wordTy]? = some sInfo)
    (hwk : sInfo.kind = .struct #[f0])
    (hop : fr.env[op.value]? = some (some newV))
    (hc : s.cells[cid]? = some (some (.agg #[oldV]))) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ (s.setCell cid (.agg #[newV])) w := by
  have hcidLt : cid < s.cells.size := (Array.getElem?_eq_some_iff.mp hc).1
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.cell cid []) wordTy [.field 0] (.store pty newV)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, Frame.value, hop, placeBase, hfr0, Frame.valueTy, hv0,
      expectSome_some, map_pure, pure_bind, selectAccess, typeInfo, ht0, hk0, pinRef]
    rfl
  have hstTy : (stepTy P wordTy (.field 0) : InterpM Env World TypeId) = pure f0.ty :=
    stepTy_field hws (by rw [fieldTys, hwk]; simp)
  have hwr : (writeCell cid [.field 0] newV : InterpM Env World Unit).run s =
      pure ((), s.setCell cid (.agg #[newV])) := by
    unfold writeCell
    have hc' : s.cells[cid] = some (.agg #[oldV]) := by
      have := Array.getElem?_eq_getElem hcidLt
      rw [hc] at this; exact Option.some.inj this.symm
    simp [getThe, MonadStateOf.get, StateT.run_bind, stateT_get_run, hcidLt, hc',
      Value.set, InterpState.setCell, Array.setIfInBounds]
  have h2 : StepTo P host I
      ⟨{ fr with work := [.walk (.cell cid []) wordTy [.field 0] (.store pty newV)] } :: rest⟩ s w
      ⟨{ fr with work := [.finish] } :: rest⟩ (s.setCell cid (.agg #[newV])) w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep,
      hstTy, typeInfo, hws, pinRef, afterPlace, storeRef, List.nil_append,
      StateT.run_map, StateT.run_bind, hwr, StateT.run_pure]
    rfl
  exact .step h1 (.step h2 (.single (stepTo_finish P host I hat.flags hat.block hat.stmt rfl)))

private theorem not256_eval (x : Nat) (hx : x < 2 ^ 256) :
    (2 ^ 256 - 1 - x % 2 ^ 256) = (2 ^ 256 - 1) - x := by
  rw [Nat.mod_eq_of_lt hx]

private theorem simpleNoFlags_noFlags' {b : Body} (h : simpleNoFlags b = true) :
    NoFlags b := by
  unfold simpleNoFlags at h
  unfold NoFlags
  cases hd : b.drops with
  | none => simp
  | some d => rw [hd] at h; simp only [Bool.and_eq_true, Array.isEmpty_iff] at h; simp [h.2]


private theorem array_mapM_pure1 {α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {f : α → m β} {a : α} {x : β} (ha : f a = pure x) :
    (#[a] : Array α).mapM f = pure #[x] := by
  simp [Array.mapM, Array.mapM.map, ha]

private theorem array_mapM_pure2 {α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {f : α → m β} {a b : α} {x y : β} (ha : f a = pure x) (hb : f b = pure y) :
    (#[a, b] : Array α).mapM f = pure #[x, y] := by
  simp [Array.mapM, Array.mapM.map, ha, hb]

private theorem array_mapM_pure3 {α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    {f : α → m β} {a b c : α} {x y z : β} (ha : f a = pure x) (hb : f b = pure y) (hc : f c = pure z) :
    (#[a, b, c] : Array α).mapM f = pure #[x, y, z] := by
  simp [Array.mapM, Array.mapM.map, ha, hb, hc]


private theorem bindVals_one {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    {v : Nat} {ty : Fe.Sonatina.Ty} {x : Fe.Sonatina.H.Val}
    (hf : x.fitsIn structs ty = true) (h : bindVals structs env [(v, ty)] [x] = some env') :
    env' = env.insert v x := by
  simp only [bindVals, List.length_cons, List.length_nil, beq_self_eq_true,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    hf, Bool.and_self, ↓reduceIte, List.foldl_cons, List.foldl_nil, Option.some.injEq] at h
  exact h.symm

private theorem bindVals_nil {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    (h : bindVals structs env [] [] = some env') : env' = env := by
  simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_right,
    List.all_nil, Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at h
  exact h.symm

private theorem env_get_insert_ne {m : HEnv} {k k' : Nat} {v : Fe.Sonatina.H.Val} (h : k ≠ k') :
    (m.insert k v)[k']? = m[k']? := by
  rw [Std.TreeMap.getElem?_insert]
  simp [h]


private theorem setVal_succ_roots0 {fr : Frame} {ri : RootInfo} {nm : Option String} {v : ValueId} {x : Value} {r : Ref}
    (hr0 : fr.body.roots[0]? = some ri) (hrk : ri.kind = .localSlot nm)
    (hf : fr.roots[0]? = some (some r)) :
    ((fr.setVal v x).succ).roots[0]? = some (some r) := by
  obtain ⟨h0r, hgr⟩ := Array.getElem?_eq_some_iff.mp hf
  obtain ⟨h0b, hgb⟩ := Array.getElem?_eq_some_iff.mp hr0
  have hlt : 0 < (fr.roots.zip fr.body.roots).size := by simp [Array.size_zip, h0r, h0b]
  simp only [Frame.succ, Frame.setVal, Array.getElem?_map, Array.getElem?_eq_getElem hlt,
    Array.getElem_zip, hgr, hgb, hrk, Option.map_some]


private theorem mkAtStmt {fr : Frame} {b : Body} {blk : Block} {st : Statement} {bid sid : Nat}
    (hb : fr.body = b) (hbl : fr.block = bid) (hst : fr.stmt = sid) (hw : fr.work = [])
    (hnf : NoFlags b) (hblk : b.blocks[bid]? = some blk) (hstm : blk.statements[sid]? = some st) :
    AtStmt fr blk st :=
  ⟨hb ▸ hnf, by rw [hb, hbl]; exact hblk, by rw [hst]; exact hstm, hw⟩

private theorem pb_eq_cap0 {pb : PlaceBase} (h : (pb == .capabilityTarget 0) = true) :
    pb = .capabilityTarget 0 := by
  cases pb <;> simp [BEq.beq, instBEqPlaceBase.beq] at h
  subst h; rfl

private theorem pb_eq_root0 {pb : PlaceBase} (h : (pb == .root 0) = true) :
    pb = .root 0 := by
  cases pb <;> simp [BEq.beq, instBEqPlaceBase.beq] at h
  subst h; rfl

private theorem path_eq_f0 {p : Array Step} (h : (p == #[.field 0]) = true) :
    p = #[.field 0] := by
  rcases p with ⟨l⟩
  cases l with
  | nil => simp [BEq.beq, List.isEqv] at h
  | cons s0 t0 =>
    cases t0 with
    | cons _ _ => simp [BEq.beq, List.isEqv] at h
    | nil =>
      cases s0 <;> simp [BEq.beq, List.isEqv, instBEqStep.beq] at h
      subst h; rfl

private theorem path_eq_f00 {p : Array Step} (h : (p == #[.field 0, .field 0]) = true) :
    p = #[.field 0, .field 0] := by
  rcases p with ⟨l⟩
  cases l with
  | nil => simp [BEq.beq, List.isEqv] at h
  | cons s0 t0 =>
    cases t0 with
    | nil => simp [BEq.beq, List.isEqv] at h
    | cons s1 t1 =>
      cases t1 with
      | cons _ _ => simp [BEq.beq, List.isEqv] at h
      | nil =>
        cases s0 <;> cases s1 <;> simp [BEq.beq, List.isEqv, instBEqStep.beq] at h
        obtain ⟨rfl, rfl⟩ := h; rfl

private theorem enter_inputsAre3 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {r0 : Ref} {n1 n2 : Int} {effects : Array (Nat × Ref)} {s : InterpState} {w : World}
    (hfn : Fe.Link2.Events.bodyOf P fid = some b)
    (hent : b.entry = 0) (hpc : b.paramCount = 3) (hinp : inputsAre3 P b = true)
    (hv0 : ∃ vi0, b.values[0]? = some vi0 ∧ P.types[vi0.ty]?.isSome = true)
    (hsz : 3 ≤ b.values.size) (hnofl : simpleNoFlags b = true)
    (hroots : b.roots.isEmpty = true) :
    let env0 : Array (Option Value) :=
      (((Array.replicate b.values.size none).setIfInBounds 0 (some (.ref r0))).setIfInBounds 1 (some (.int n1))).setIfInBounds 2 (some (.int n2))
    EnterOk P host I fid #[.ref r0, .int n1, .int n2] effects s w
      { func := fid, body := b, block := 0, stmt := 0, env := env0, roots := #[], borrows := #[], pending := none, sessions := #[], flags := #[], work := [] } s w := by
  intro env0
  unfold Fe.Link2.Events.bodyOf nBodyOf at hfn
  cases hf : P.funcs[fid]? with
  | none => simp [hf] at hfn
  | some fn =>
    rw [hf] at hfn
    cases hfk : fn.kind <;> simp [hfk] at hfn
    rename_i owner proj dimpl res body
    subst body
    unfold inputsAre3 at hinp
    simp only [Bool.and_eq_true] at hinp
    obtain ⟨⟨hnc1, hnc2⟩, hinpL⟩ := hinp
    obtain ⟨vi0, hvi0, hty0⟩ := hv0
    have ⟨vi1, hvi1, hty1, hcap1⟩ : ∃ vi1, b.values[1]? = some vi1 ∧ P.types[vi1.ty]?.isSome = true ∧ capTy P vi1.ty = false := by
      unfold nonCapVal at hnc1
      cases h1 : b.values[1]? with
      | none => simp [h1] at hnc1
      | some vi1 => rw [h1] at hnc1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc1; exact ⟨vi1, rfl, hnc1.1, hnc1.2⟩
    have ⟨vi2, hvi2, hty2, hcap2⟩ : ∃ vi2, b.values[2]? = some vi2 ∧ P.types[vi2.ty]?.isSome = true ∧ capTy P vi2.ty = false := by
      unfold nonCapVal at hnc2
      cases h2 : b.values[2]? with
      | none => simp [h2] at hnc2
      | some vi2 => rw [h2] at hnc2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc2; exact ⟨vi2, rfl, hnc2.1, hnc2.2⟩
    cases hi : b.inputs.toList with
    | nil => simp [hi] at hinpL
    | cons i0 t0 =>
      cases t0 with
      | nil => simp [hi] at hinpL
      | cons i1 t1 =>
        cases t1 with
        | nil => simp [hi] at hinpL
        | cons i2 t2 =>
          cases t2 with
          | cons _ _ => simp [hi] at hinpL
          | nil =>
            rw [hi] at hinpL
            rcases i0 with ⟨inp0, tgt0⟩
            rcases i1 with ⟨inp1, tgt1⟩
            rcases i2 with ⟨inp2, tgt2⟩
            cases inp0 <;> cases inp1 <;> cases inp2 <;> try (simp at hinpL)
            rename_i p0 sp0 sc0 p1 sp1 sc1 p2 sp2 sc2
            cases p0 <;> cases sc0 <;> try (simp at hinpL)
            cases p1 with | zero => simp at hinpL | succ p1' =>
            cases p1' <;> cases sc1 <;> try (simp at hinpL)
            cases p2 with | zero => simp at hinpL | succ p2' =>
            cases p2' with | zero => simp at hinpL | succ p2'' =>
            cases p2'' <;> cases sc2 <;> try (simp at hinpL)
            cases tgt0 <;> cases tgt1 <;> cases tgt2 <;> try (simp at hinpL)
            rename_i tv0 tv1 tv2
            cases tv0 <;> try (simp at hinpL)
            cases tv1 with | zero => simp at hinpL | succ tv1' =>
            cases tv1' <;> try (simp at hinpL)
            cases tv2 with | zero => simp at hinpL | succ tv2' =>
            cases tv2' with | zero => simp at hinpL | succ tv2'' =>
            cases tv2'' <;> try (simp at hinpL)
            have hrEmpty : b.roots = #[] := Array.isEmpty_iff.mp hroots
            have hflEmpty : (b.drops.map (·.flags)).getD #[] = #[] := by
              unfold simpleNoFlags at hnofl
              cases hd : b.drops with
              | none => rfl
              | some d => rw [hd] at hnofl; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hnofl; simp [hnofl.1]
            let frInit : Frame := { func := fid, body := b, block := 0, stmt := 0, env := Array.replicate b.values.size none, roots := #[], borrows := #[], pending := none, sessions := #[], flags := #[], work := [] }
            have hfl : (frInit.applyFlags (.blockStart 0) : InterpM Env World Frame) = pure frInit :=
              applyFlags_eq (fr := frInit) (simpleNoFlags_noFlags' hnofl) _
            have hmat0 : (materialize P vi0.ty (.ref r0) : InterpM Env World Value) = pure (.ref r0) :=
              materialize_ref_view hty0
            have hmat1 : (materialize P vi1.ty (.int n1) : InterpM Env World Value) = pure (.int n1) :=
              materialize_nonCap hty1 hcap1
            have hmat2 : (materialize P vi2.ty (.int n2) : InterpM Env World Value) = pure (.int n2) :=
              materialize_nonCap hty2 hcap2
            have hvt0 : (frInit.valueTy 0 : InterpM Env World TypeId) = pure vi0.ty := by
              simp [Frame.valueTy, frInit, hvi0, expectSome_some]
            have hdef0 : 0 < frInit.env.size := by simp [frInit]; omega
            let frA := frInit.setVal 0 (.ref r0)
            have hvt1 : (frA.valueTy 1 : InterpM Env World TypeId) = pure vi1.ty := by
              simp [Frame.valueTy, frA, frInit, hvi1, expectSome_some]
            have hdef1 : 1 < frA.env.size := by simp [frA, frInit]; omega
            let frB := frA.setVal 1 (.int n1)
            have hvt2 : (frB.valueTy 2 : InterpM Env World TypeId) = pure vi2.ty := by
              simp [Frame.valueTy, frB, frA, frInit, hvi2, expectSome_some]
            have hdef2 : 2 < frB.env.size := by simp [frB, frA, frInit]; omega
            unfold EnterOk
            simp only [enter, hf, hfk, expectSome_some, pure_bind, hpc, List.size_toArray, List.length_cons,
              List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hrEmpty, Array.mapM_empty,
              hent, hflEmpty]
            change (((do
              let fr ← frInit.applyFlags (.blockStart 0)
              b.inputs.foldlM _ fr).run s).run).exec I w = _
            rw [hfl]
            have ha0 : #[Value.ref r0, Value.int n1, Value.int n2][0]? = some (.ref r0) := rfl
            have ha1 : #[Value.ref r0, Value.int n1, Value.int n2][1]? = some (.int n1) := rfl
            have ha2 : #[Value.ref r0, Value.int n1, Value.int n2][2]? = some (.int n2) := rfl
            simp only [pure_bind, ← Array.foldlM_toList, hi, List.foldlM_cons, List.foldlM_nil,
              show (0 + 1 : Nat) = 1 from rfl, show (1 : Nat).succ = 2 from rfl, ha0, ha1, ha2,
              expectSome_some, hvt0, hmat0, define_eq hdef0,
              show frInit.setVal 0 (.ref r0) = frA from rfl]
            cases r0 with
            | host sp _ _ =>
              cases sp <;> (
                simp only [pure_bind, hmat0, show frInit.setVal 0 _ = frA from rfl, hvt1, hmat1, define_eq hdef1,
                  show frA.setVal 1 (.int n1) = frB from rfl, hvt2, hmat2, define_eq hdef2,
                  StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                simp [Frame.setVal, frB, frA, frInit, env0, hrEmpty])
            | _ =>
              simp only [pure_bind, hmat0, show frInit.setVal 0 _ = frA from rfl, hvt1, hmat1, define_eq hdef1,
                show frA.setVal 1 (.int n1) = frB from rfl, hvt2, hmat2, define_eq hdef2,
                StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
              simp [Frame.setVal, frB, frA, frInit, env0, hrEmpty]

private theorem enter_inputsAre3_root1 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {ri : RootInfo} {nm : Option String} {r0 : Ref} {n1 n2 : Int}
    {effects : Array (Nat × Ref)} {s : InterpState} {w : World}
    (hfn : Fe.Link2.Events.bodyOf P fid = some b)
    (hent : b.entry = 0) (hpc : b.paramCount = 3) (hinp : inputsAre3 P b = true)
    (hv0 : ∃ vi0, b.values[0]? = some vi0 ∧ P.types[vi0.ty]?.isSome = true)
    (hsz : 3 ≤ b.values.size) (hnofl : simpleNoFlags b = true)
    (hrsz : b.roots.size = 1) (hr0 : b.roots[0]? = some ri) (hrk : ri.kind = .localSlot nm) :
    let env0 : Array (Option Value) :=
      (((Array.replicate b.values.size none).setIfInBounds 0 (some (.ref r0))).setIfInBounds 1 (some (.int n1))).setIfInBounds 2 (some (.int n2))
    let s1 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push ri.ty }
    EnterOk P host I fid #[.ref r0, .int n1, .int n2] effects s w
      { func := fid, body := b, block := 0, stmt := 0, env := env0, roots := #[some (.cell s.cells.size [])], borrows := #[], pending := none, sessions := #[], flags := #[], work := [] } s1 w := by
  intro env0 s1
  unfold Fe.Link2.Events.bodyOf nBodyOf at hfn
  cases hf : P.funcs[fid]? with
  | none => simp [hf] at hfn
  | some fn =>
    rw [hf] at hfn
    cases hfk : fn.kind <;> simp [hfk] at hfn
    rename_i owner proj dimpl res body
    subst body
    unfold inputsAre3 at hinp
    simp only [Bool.and_eq_true] at hinp
    obtain ⟨⟨hnc1, hnc2⟩, hinpL⟩ := hinp
    obtain ⟨vi0, hvi0, hty0⟩ := hv0
    have ⟨vi1, hvi1, hty1, hcap1⟩ : ∃ vi1, b.values[1]? = some vi1 ∧ P.types[vi1.ty]?.isSome = true ∧ capTy P vi1.ty = false := by
      unfold nonCapVal at hnc1
      cases h1 : b.values[1]? with
      | none => simp [h1] at hnc1
      | some vi1 => rw [h1] at hnc1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc1; exact ⟨vi1, rfl, hnc1.1, hnc1.2⟩
    have ⟨vi2, hvi2, hty2, hcap2⟩ : ∃ vi2, b.values[2]? = some vi2 ∧ P.types[vi2.ty]?.isSome = true ∧ capTy P vi2.ty = false := by
      unfold nonCapVal at hnc2
      cases h2 : b.values[2]? with
      | none => simp [h2] at hnc2
      | some vi2 => rw [h2] at hnc2; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnc2; exact ⟨vi2, rfl, hnc2.1, hnc2.2⟩
    cases hi : b.inputs.toList with
    | nil => simp [hi] at hinpL
    | cons i0 t0 =>
      cases t0 with
      | nil => simp [hi] at hinpL
      | cons i1 t1 =>
        cases t1 with
        | nil => simp [hi] at hinpL
        | cons i2 t2 =>
          cases t2 with
          | cons _ _ => simp [hi] at hinpL
          | nil =>
            rw [hi] at hinpL
            rcases i0 with ⟨inp0, tgt0⟩
            rcases i1 with ⟨inp1, tgt1⟩
            rcases i2 with ⟨inp2, tgt2⟩
            cases inp0 <;> cases inp1 <;> cases inp2 <;> try (simp at hinpL)
            rename_i p0 sp0 sc0 p1 sp1 sc1 p2 sp2 sc2
            cases p0 <;> cases sc0 <;> try (simp at hinpL)
            cases p1 with | zero => simp at hinpL | succ p1' =>
            cases p1' <;> cases sc1 <;> try (simp at hinpL)
            cases p2 with | zero => simp at hinpL | succ p2' =>
            cases p2' with | zero => simp at hinpL | succ p2'' =>
            cases p2'' <;> cases sc2 <;> try (simp at hinpL)
            cases tgt0 <;> cases tgt1 <;> cases tgt2 <;> try (simp at hinpL)
            rename_i tv0 tv1 tv2
            cases tv0 <;> try (simp at hinpL)
            cases tv1 with | zero => simp at hinpL | succ tv1' =>
            cases tv1' <;> try (simp at hinpL)
            cases tv2 with | zero => simp at hinpL | succ tv2' =>
            cases tv2' with | zero => simp at hinpL | succ tv2'' =>
            cases tv2'' <;> try (simp at hinpL)
            have hrArr : b.roots = #[ri] := by
              rcases b_r : b.roots with ⟨l⟩
              cases l with
              | nil => simp [b_r] at hrsz
              | cons r0_ rt =>
                cases rt with
                | cons _ _ => simp [b_r] at hrsz
                | nil => rw [b_r] at hr0; simp at hr0; subst hr0; rfl
            have hflEmpty : (b.drops.map (·.flags)).getD #[] = #[] := by
              unfold simpleNoFlags at hnofl
              cases hd : b.drops with
              | none => rfl
              | some d => rw [hd] at hnofl; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hnofl; simp [hnofl.1]
            let frInit : Frame := { func := fid, body := b, block := 0, stmt := 0, env := Array.replicate b.values.size none, roots := #[some (.cell s.cells.size [])], borrows := #[], pending := none, sessions := #[], flags := #[], work := [] }
            have hfl : (frInit.applyFlags (.blockStart 0) : InterpM Env World Frame) = pure frInit :=
              applyFlags_eq (fr := frInit) (simpleNoFlags_noFlags' hnofl) _
            have hmat0 : (materialize P vi0.ty (.ref r0) : InterpM Env World Value) = pure (.ref r0) :=
              materialize_ref_view hty0
            have hmat1 : (materialize P vi1.ty (.int n1) : InterpM Env World Value) = pure (.int n1) :=
              materialize_nonCap hty1 hcap1
            have hmat2 : (materialize P vi2.ty (.int n2) : InterpM Env World Value) = pure (.int n2) :=
              materialize_nonCap hty2 hcap2
            have hvt0 : (frInit.valueTy 0 : InterpM Env World TypeId) = pure vi0.ty := by
              simp [Frame.valueTy, frInit, hvi0, expectSome_some]
            have hdef0 : 0 < frInit.env.size := by simp [frInit]; omega
            let frA := frInit.setVal 0 (.ref r0)
            have hvt1 : (frA.valueTy 1 : InterpM Env World TypeId) = pure vi1.ty := by
              simp [Frame.valueTy, frA, frInit, hvi1, expectSome_some]
            have hdef1 : 1 < frA.env.size := by simp [frA, frInit]; omega
            let frB := frA.setVal 1 (.int n1)
            have hvt2 : (frB.valueTy 2 : InterpM Env World TypeId) = pure vi2.ty := by
              simp [Frame.valueTy, frB, frA, frInit, hvi2, expectSome_some]
            have hdef2 : 2 < frB.env.size := by simp [frB, frA, frInit]; omega
            have hnewCell : (newCell ri.ty none : InterpM Env World Nat).run s = pure (s.cells.size, s1) := rfl
            have ha0 : #[Value.ref r0, Value.int n1, Value.int n2][0]? = some (.ref r0) := rfl
            have ha1 : #[Value.ref r0, Value.int n1, Value.int n2][1]? = some (.int n1) := rfl
            have ha2 : #[Value.ref r0, Value.int n1, Value.int n2][2]? = some (.int n2) := rfl
            have hpush1 : (Array.emptyWithCapacity (0 + 1)).push (some (Ref.cell s.cells.size [])) = #[some (Ref.cell s.cells.size [])] := rfl
            unfold EnterOk
            simp only [enter, hf, hfk, expectSome_some, pure_bind, hpc, List.size_toArray, List.length_cons,
              List.length_nil, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hrArr]
            simp only [StateT.run_bind, Array.mapM, Array.mapM.map, List.size_toArray, List.length_cons,
              List.length_nil, show (0 : Nat) < 1 by decide, ↓reduceDIte, List.getElem_toArray,
              List.getElem_cons_zero, hrk, StateT.run_map, hnewCell, map_pure, pure_bind,
              show ¬ (1 : Nat) < 1 by decide, StateT.run_pure, hpush1,
              hent, hflEmpty]
            have hfl' : Frame.applyFlags ({ func := fid, body := b, block := 0, stmt := 0, env := Array.replicate b.values.size none, roots := #[some (Ref.cell s.cells.size [])], borrows := #[], pending := none, sessions := #[] } : Frame) (.blockStart 0) = pure frInit := hfl
            rw [hfl']
            simp only [StateT.run_pure, pure_bind,
              ← Array.foldlM_toList, hi, List.foldlM_cons, List.foldlM_nil,
              show (0 + 1 : Nat) = 1 from rfl, show (1 : Nat).succ = 2 from rfl, ha0, ha1, ha2,
              expectSome_some, hvt0, hmat0, define_eq hdef0,
              show frInit.setVal 0 (.ref r0) = frA from rfl]
            have hzip1 : ∀ (k : Nat),
                Array.map (fun x : Option Ref × RootInfo => match x.2.kind with | .temporary s => if s == k then none else x.1 | .capabilityRepresentation s => if s == k then none else x.1 | _ => x.1)
                  ((#[some (Ref.cell s.cells.size [])] : Array (Option Ref)).zip #[ri]) = #[some (Ref.cell s.cells.size [])] := by
              intro k; simp [hrk]
            cases r0 with
            | host sp _ _ =>
              cases sp <;> (
                simp only [pure_bind, hmat0, show frInit.setVal 0 _ = frA from rfl, hvt1, hmat1, define_eq hdef1,
                  show frA.setVal 1 (.int n1) = frB from rfl, hvt2, hmat2, define_eq hdef2,
                  StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                simp [Frame.setVal, frB, frA, frInit, env0, hrArr, hrk])
            | _ =>
              simp only [pure_bind, hmat0, show frInit.setVal 0 _ = frA from rfl, hvt1, hmat1, define_eq hdef1,
                show frA.setVal 1 (.int n1) = frB from rfl, hvt2, hmat2, define_eq hdef2,
                StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
              simp [Frame.setVal, frB, frA, frInit, env0, hrArr, hrk]

private theorem execBodyM_step_ok {S : HSection} {I : ExecutionEnv}
    {M : String → List Fe.Sonatina.H.Val → Fe.Sonatina.H.State → FOut → Prop}
    {env : HEnv} {st : HStmt} {rest : List HStmt} {hs hs' : Fe.Sonatina.H.State}
    {vals : List Fe.Sonatina.H.Val} {bo : BOut}
    (hstep : stepInst S.ctx I env hs st.inst = .ok vals hs')
    (hnoSpecial : ¬ (st.inst matches .base (.alloca ..)) ∧ ¬ (st.inst matches .objAlloc ..) ∧
      ¬ (st.inst matches .base (.malloc ..)) ∧ ¬ (st.inst matches .base (.call ..)))
    (hrun : ExecBodyM S I M env (st :: rest) hs bo) :
    ∃ env', bindVals S.module.structs env st.dsts vals = some env' ∧ ExecBodyM S I M env' rest hs' bo := by
  cases hrun with
  | step hi hb hr => rw [hstep] at hi; cases hi; exact ⟨_, hb, hr⟩
  | exit hi => rw [hstep] at hi; cases hi
  | ub hi => rw [hstep] at hi; cases hi
  | alloca hsi _ _ _ _ _ => exact absurd (by rw [hsi]) hnoSpecial.1
  | objAlloc hsi _ _ _ _ _ => exact absurd (by rw [hsi]) hnoSpecial.2.1
  | malloc hsi _ _ _ _ _ _ _ => exact absurd (by rw [hsi]) hnoSpecial.2.2.1
  | exhausted hsi _ _ _ => exact absurd (by rw [hsi]) hnoSpecial.2.2.1
  | call hsi _ _ _ _ _ => exact absurd (by rw [hsi]) hnoSpecial.2.2.2
  | callHalt hsi _ _ _ => exact absurd (by rw [hsi]) hnoSpecial.2.2.2

private theorem execBodyM_call {S : HSection} {I : ExecutionEnv}
    {M : String → List Fe.Sonatina.H.Val → Fe.Sonatina.H.State → FOut → Prop}
    {env : HEnv} {dsts : List (Nat × Fe.Sonatina.Ty)} {g : String} {ops : List Fe.Sonatina.Operand}
    {rest : List HStmt} {hs : Fe.Sonatina.H.State} {bo : BOut}
    {vs : List Fe.Sonatina.H.Val}
    (hargs : ops.mapM (evalOp env) = some vs)
    (hrun : ExecBodyM S I M env (⟨dsts, .base (.call g ops)⟩ :: rest) hs bo) :
    (∃ vals hs' env', M g vs hs (.ret vals hs') ∧
      bindVals S.module.structs env dsts vals = some env' ∧ ExecBodyM S I M env' rest hs' bo) ∨
    (∃ out, bo = .halt out ∧ M g vs hs (.halt out)) := by
  cases hrun with
  | step hi _ _ => simp [stepInst] at hi
  | exit hi => simp [stepInst] at hi
  | ub hi => simp [stepInst] at hi
  | alloca hsi _ _ _ _ _ => cases hsi
  | objAlloc hsi _ _ _ _ _ => cases hsi
  | malloc hsi _ _ _ _ _ _ _ => cases hsi
  | exhausted hsi _ _ _ => cases hsi
  | call hsi ha hm _ hb hr =>
    cases hsi
    rw [hargs] at ha; cases ha
    exact .inl ⟨_, _, _, hm, hb, hr⟩
  | callHalt hsi ha hm _ =>
    cases hsi
    rw [hargs] at ha; cases ha
    exact .inr ⟨_, rfl, hm⟩

private theorem execBodyM_call_exec {S : HSection} {I : ExecutionEnv}
    {M : String → List Fe.Sonatina.H.Val → Fe.Sonatina.H.State → FOut → Prop}
    {env : HEnv} {dsts : List (Nat × Fe.Sonatina.Ty)} {g : String} {ops : List Fe.Sonatina.Operand}
    {rest : List HStmt} {hs : Fe.Sonatina.H.State} {bo : BOut}
    {vs : List Fe.Sonatina.H.Val}
    (hargs : ops.mapM (evalOp env) = some vs)
    (hrun : ExecBodyM S I M env (⟨dsts, .base (.call g ops)⟩ :: rest) hs bo) :
    (∃ vals hs' env', ExecFuncM S I M g vs hs (.ret vals hs') ∧
      bindVals S.module.structs env dsts vals = some env' ∧ ExecBodyM S I M env' rest hs' bo) ∨
    (∃ out, bo = .halt out ∧ ExecFuncM S I M g vs hs (.halt out)) := by
  cases hrun with
  | step hi _ _ => simp [stepInst] at hi
  | exit hi => simp [stepInst] at hi
  | ub hi => simp [stepInst] at hi
  | alloca hsi _ _ _ _ _ => cases hsi
  | objAlloc hsi _ _ _ _ _ => cases hsi
  | malloc hsi _ _ _ _ _ _ _ => cases hsi
  | exhausted hsi _ _ _ => cases hsi
  | call hsi ha _ hfn hb hr =>
    cases hsi
    rw [hargs] at ha; cases ha
    exact .inl ⟨_, _, _, hfn, hb, hr⟩
  | callHalt hsi ha _ hfn =>
    cases hsi
    rw [hargs] at ha; cases ha
    exact .inr ⟨_, rfl, hfn⟩

private theorem recOf_mem {fns : List FnRec} {g : String} {r : FnRec} (h : recOf fns g = some r) :
    r ∈ fns ∧ r.symbol = g := by
  unfold recOf at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa [beq_iff_eq] using List.find?_some h⟩

private theorem argsRelB_u256_2 {G : W} {s : InterpState} {r : FnRec} {a0 a1 : Nat}
    (ha : r.arity = 2)
    (hp : r.params = [⟨.param 0, .word 256 false⟩, ⟨.param 1, .word 256 false⟩])
    (h0 : a0 < 2 ^ 256) (h1 : a1 < 2 ^ 256) :
    ArgsRelB G s r #[.int a0, .int a1] #[] [.int 256 a0, .int 256 a1] := by
  refine ⟨by simp [ha], by simp [hp], ?_, fun _ _ h => by simp at h⟩
  intro j p x hpj hxj
  rw [hp] at hpj
  match j with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hpj hxj
    subst hpj hxj
    refine ⟨.int a0, rfl, rfl, ?_, by decide, ?_⟩
    · simp only [Sem.IntTy.pattern]; rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h0)]; rfl
    · simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; omega
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hpj hxj
    subst hpj hxj
    refine ⟨.int a1, rfl, rfl, ?_, by decide, ?_⟩
    · simp only [Sem.IntTy.pattern]; rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h1)]; rfl
    · simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; omega
  | _ + 2 => simp at hpj

private theorem argsRelB_word_1 {G : W} {s : InterpState} {r : FnRec} {bits a0 : Nat}
    (ha : r.arity = 1)
    (hp : r.params = [⟨.param 0, .word bits false⟩])
    (hb1 : bits ≠ 1) (h0 : a0 < 2 ^ bits) :
    ArgsRelB G s r #[.int a0] #[] [.int bits a0] := by
  refine ⟨by simp [ha], by simp [hp], ?_, fun _ _ h => by simp at h⟩
  intro j p x hpj hxj
  rw [hp] at hpj
  match j with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hpj hxj
    subst hpj hxj
    refine ⟨.int a0, rfl, rfl, ?_, hb1, ?_⟩
    · simp only [Sem.IntTy.pattern]
      have hmod : (a0 : Int) % ((2 ^ bits : Nat) : Int) = (a0 : Int) := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h0)
      rw [hmod]; rfl
    · simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      have hpow : ((2 ^ bits : Nat) : Int) = (2 : Int) ^ bits := by push_cast; rfl
      have hlt : (a0 : Int) < (2 : Int) ^ bits := by rw [← hpow]; exact_mod_cast h0
      omega
  | _ + 1 => simp at hpj

private theorem erasedCapsRel_ints {P : Program} {r : FnRec} {args : Array Value}
    (h : ∀ (i : Nat) a, args[i]? = some a → ∃ n : Int, a = Value.int n) : ErasedCapsRel P r args := by
  intro i a _ ha
  obtain ⟨n, rfl⟩ := h i a ha
  intro rf hcon; cases hcon

private theorem valRel_u256_unpack {G : W} {s : InterpState} {v : Value} {hv : Option Fe.Sonatina.H.Val}
    (h : ValRel G s (.word 256 false) v hv) :
    ∃ x : Nat, x < 2 ^ 256 ∧ v = .int x ∧ hv = some (.int 256 x) := by
  cases hv with
  | none => cases v <;> simp [ValRel] at h
  | some u =>
    cases v with
    | int n =>
      cases u with
      | int b x =>
        obtain ⟨rfl, rfl, _, hfits⟩ := h
        have hnb : 0 ≤ n ∧ n < (2 ^ 256 : Int) := by
          simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hfits
          omega
        have hpat : (Sem.IntTy.mk 256 false).pattern n = n.toNat := by simp only [Sem.IntTy.pattern]; omega
        exact ⟨n.toNat, by omega, congrArg Value.int (Int.toNat_of_nonneg hnb.1).symm, by simp [hpat]⟩
      | _ => simp [ValRel] at h
    | bool _ => cases u <;> simp [ValRel] at h
    | _ => simp [ValRel] at h

private theorem succ_setVal_env_ne (fr : Frame) {v i : ValueId} {val : Value} (h : i ≠ v) :
    (fr.setVal v val).succ.env[i]? = fr.env[i]? :=
  setVal_env_ne h

/-! ### Section 4: `SolWord::set<T>` Soundness -/

/-- Soundness of `SolWord::set<T>` on a tracked temporary single-word object `eTmp ∈ G.objs`. -/
theorem solWordSet_sound {B : Budgets} {P : Program} {S : HSection} {fns : List FnRec}
    {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {M : String → List Fe.Sonatina.H.Val → Fe.Sonatina.H.State → FOut → Prop}
    {setU : String} {setN : FuncId} {wTy : Fe.Sonatina.Ty} {bits myBudget : Nat}
    {eTmp : ObjEntry} {offU valU : Nat} {curVal : Int}
    {G : W} {s : InterpState} {w : World} {hs : Fe.Sonatina.H.State} {o : FOut}
    {rest : List Frame}
    (hok : solWordSetRecOk B P S.module fns setU setN wTy bits myBudget = true)
    (hM : ∀ r' fid' vs' hs' o', r' ∈ fns → r'.func? = some fid' → M r'.symbol vs' hs' o' →
      CalleeOk B P regionLen creations I r' fid' vs' hs' o')
    (hbud : myBudget > 0 → G.req0 + G.spent + myBudget < heapBudget)
    (heTmp : eTmp ∈ G.objs) (hcls : eTmp.cls = singleWordCls) (hty : eTmp.ty = singleWordTy)
    (hcell : s.cells[eTmp.cell]? = some (some (.agg #[.int curVal])))
    (hoff : offU < 2 ^ 256) (hval : valU < 2 ^ bits)
    (hrel : StRel G s w hs)
    (hrun : ExecFuncM S I M setU [.ptr eTmp.block 0, .int 256 offU, .int bits valU] hs o) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ G' s' w', ∃ (newVal : Nat), G ≤ G' ∧ G'.spent ≤ G.spent + myBudget ∧
        s.cells.size ≤ s'.cells.size ∧
        (∀ id, id < s.cells.size → id ≠ eTmp.cell → (id ∈ G.frozen ∨ ¬ ∃ e ∈ G.objs, e.cell = id) →
          s'.cells[id]? = s.cells[id]?) ∧
        (∀ e ∈ G'.objs, e.cell < s.cells.size → ∃ e' ∈ G.objs, e'.cell = e.cell) ∧
        (∀ id, id < s.cells.size → ∀ x, s.cells[id]? = some (some x) → ∃ x', s'.cells[id]? = some (some x')) ∧
        ReturnsTo P (specHost regionLen creations) I setN
          #[.ref (.cell eTmp.cell []), .int offU, .int valU] #[] rest s w .unit s' w' ∧
        vals = [] ∧ newVal < 2 ^ 256 ∧
        s'.cells[eTmp.cell]? = some (some (.agg #[.int newVal])) ∧
        StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → QuietB rest →
      ∃ e, ExitsWith P (specHost regionLen creations) I setN
        #[.ref (.cell eTmp.cell []), .int offU, .int valU] #[] rest s w e ∧ OutMatches out e) := by
  unfold solWordSetRecOk at hok
  split at hok; swap; · cases hok
  rename_i vObj wTy' vOff vVal bits' b1 b huSingle hbodyN
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwTy', hbits'⟩, hSingleStruct⟩, hbitsPos⟩, hbitsNe1⟩, hbitsLt256⟩, hwidths⟩,
    hbEnt⟩, hbPC⟩, hbBlks⟩, hbRoots⟩, hbNoFl⟩, hbInp3⟩, hv0Cap⟩, hbodyMatch⟩ := hok
  subst hwTy'; subst bits'
  obtain ⟨wName, rfl, hwLookup⟩ := isSingleI256Struct_spec hSingleStruct
  obtain ⟨hwhT, hwSz, hwGep, _⟩ := singleStruct_props hwLookup
  cases hv0_ : b.values[0]? with
  | none => simp [hv0_] at hv0Cap
  | some vInfo0 =>
    rw [hv0_] at hv0Cap; dsimp only at hv0Cap
    cases ht0_ : P.types[vInfo0.ty]? with
    | none => simp [ht0_] at hv0Cap
    | some tInfo0 =>
      rw [ht0_] at hv0Cap
      cases hk0_ : tInfo0.kind <;> simp [hk0_] at hv0Cap
      rename_i ck0 wordTy
      cases ck0 <;> simp at hv0Cap
      obtain ⟨sInfoW, f0W, hwsW, hwkW, _⟩ := isSingleU256StructN_spec hv0Cap
      split at hbodyMatch; swap; · cases hbodyMatch
      rename_i vSh gShiftU aOff bits1 vFm gMaskU bits2 vMask aSh1 aFm vP0 wTy1 aObj0
        vCur aP0 vNotM aMask1 vClr aCur aNotM vPk gPackU aVal vShV aSh2 aPk
        vMaskedV aShV aMask2 vNew aClr aMaskedV vP1 wTy2 aObj1 aP1 aNew nb0
        hb1Body hb1Term hnb0
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbodyMatch
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
        hbits1, hbits⟩, hwTy1⟩, hwTy2⟩, haOff⟩, haSh1⟩, haFm⟩, haObj0⟩, haP0⟩, haMask1⟩, haCur⟩,
        haNotM⟩, haVal⟩, haSh2⟩, haPk⟩, haShV⟩, haMask2⟩, haClr⟩, haMaskedV⟩, haObj1⟩, haP1⟩, haNew⟩,
        hvObjOff⟩, hvObjVal⟩, hvOffVal⟩,
        hvValSh⟩, hvValFm⟩, hvValM⟩, hvValP0⟩, hvValCur⟩, hvValNotM⟩, hvValClr⟩,
        hvObjSh⟩, hvObjFm⟩, hvObjM⟩, hvObjP0⟩, hvObjCur⟩, hvObjNotM⟩, hvObjClr⟩,
        hvObjPk⟩, hvObjShV⟩, hvObjMV⟩, hvObjNew⟩,
        hvShFm⟩, hvShM⟩, hvShP0⟩, hvShCur⟩, hvShNotM⟩, hvShClr⟩, hvShPk⟩,
        hvMP0⟩, hvMCur⟩, hvMNotM⟩, hvMClr⟩, hvMPk⟩, hvMShV⟩, hvCurNotM⟩,
        hvClrPk⟩, hvClrShV⟩, hvClrMV⟩, hvNewP1⟩, hnb0Params⟩, hnb0Match⟩ := hbodyMatch
      subst bits1 bits2 wTy1 wTy2 aOff aSh1 aFm aObj0 aP0 aMask1 aCur aNotM aVal
        aSh2 aPk aShV aMask2 aClr aMaskedV aObj1 aP1 aNew
      obtain ⟨hnb0Term, hnb0Match⟩ := hnb0Match
      have hnb0Term : nb0.terminator = .return none := by
        cases ht : nb0.terminator <;> simp [ht] at hnb0Term
        rename_i ro; cases ro <;> simp at hnb0Term; rfl
      split at hnb0Match; swap; · cases hnb0Match
      rename_i st0 st1 st2 st3 st4 st5 st6 st7 st8 st9 st10 st11 st12 st13 st14 st15 hnb0Stmts
      rcases st0 with ⟨sid0, k0⟩; rcases st1 with ⟨sid1, k1⟩; rcases st2 with ⟨sid2, k2⟩; rcases st3 with ⟨sid3, k3⟩
      rcases st4 with ⟨sid4, k4⟩; rcases st5 with ⟨sid5, k5⟩; rcases st6 with ⟨sid6, k6⟩; rcases st7 with ⟨sid7, k7⟩
      rcases st8 with ⟨sid8, k8⟩; rcases st9 with ⟨sid9, k9⟩; rcases st10 with ⟨sid10, k10⟩; rcases st11 with ⟨sid11, k11⟩
      rcases st12 with ⟨sid12, k12⟩; rcases st13 with ⟨sid13, k13⟩; rcases st14 with ⟨sid14, k14⟩; rcases st15 with ⟨sid15, k15⟩
      dsimp only at hnb0Match
      split at hnb0Match; swap; · cases hnb0Match
      rename_i vB1 cb1 vSh0 cs1 gShiftN aShift eShift vShN fSh vB2 cb2
      split at hnb0Match; swap; · cases hnb0Match
      rename_i vFmN cs4 gMaskN aMask eMask vM0 opFm opSh1 vMN fM vCurN plLd mdLd
      split at hnb0Match; swap; · cases hnb0Match
      rename_i vNotMN opM1 vClrN opCur opNotM vPkN cs10 gPackN aPack ePack vShVN opPk opSh2
      split at hnb0Match; swap; · cases hnb0Match
      rename_i vMskVN opShV opM2 vNewN opClr opMskV plSt svNew vUnit
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hnb0Match
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
        hcb1, hcb2⟩, haShift⟩, hfSh⟩, haMask⟩, hopFm⟩, hopSh1⟩, hfM⟩,
        hplLdBase⟩, hplLdPath⟩, hplLdTy⟩, hopM1⟩, hopCur⟩, hopNotM⟩, haPack⟩,
        hopPk⟩, hopSh2⟩, hopShV⟩, hopM2⟩, hopClr⟩, hopMskV⟩,
        hplStBase⟩, hplStPath⟩, hplStTy⟩, hsvNew⟩,
        hvB1Lt⟩, hvSh0Lt⟩, hvShNLt⟩, hvB2Lt⟩, hvFmNLt⟩, hvM0Lt⟩, hvMNLt⟩,
        hvCurNLt⟩, hvNotMNLt⟩, hvClrNLt⟩, hvPkNLt⟩, hvShVNLt⟩, hvMskVNLt⟩, hvNewNLt⟩, hvUnitLt⟩,
        hvB1_1⟩, hvB1_0⟩, hvB1_2⟩, hvSh0_0⟩, hvSh0_2⟩,
        hvShN_0⟩, hvShN_2⟩, hvShN_B2⟩, hvShN_Fm⟩, hvShN_M0⟩, hvShN_M⟩,
        hvShN_Cur⟩, hvShN_NotM⟩, hvShN_Clr⟩, hvShN_Pk⟩,
        hvB2_0⟩, hvB2_2⟩, hvFm_0⟩, hvFm_2⟩, hvM0_0⟩, hvM0_2⟩,
        hvMN_0⟩, hvMN_2⟩, hvMN_Cur⟩, hvMN_NotM⟩, hvMN_Clr⟩, hvMN_Pk⟩, hvMN_ShV⟩,
        hvCur_0⟩, hvCur_2⟩, hvCur_NotM⟩, hvNotM_0⟩, hvNotM_2⟩,
        hvClr_0⟩, hvClr_2⟩, hvClr_Pk⟩, hvClr_ShV⟩, hvClr_MskV⟩,
        hvPk_0⟩, hvShV_0⟩, hvMskV_0⟩, hvNew_0⟩,
        hU256_Fm⟩, hU256_MN⟩, hU256_Cur⟩, hU256_Pk⟩, hU256_ShV⟩, hU256_Clr⟩, hcallees⟩ := hnb0Match
      cases hrcS : recOf fns gShiftU with
      | none => simp [hrcS] at hcallees
      | some rShift =>
        cases hrcM : recOf fns gMaskU with
        | none => simp [hrcS, hrcM] at hcallees
        | some rMask =>
          cases hrcP : recOf fns gPackU with
          | none => simp [hrcS, hrcM, hrcP] at hcallees
          | some rPack =>
            rw [hrcS, hrcM, hrcP] at hcallees
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcallees
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrSf, hrSa⟩, hrSp⟩, hrSr⟩, hbS⟩, hrMf⟩, hrMa⟩, hrMp⟩, hrMr⟩, hbM⟩,
              hrPf⟩, hrPa⟩, hrPp⟩, hrPr⟩, hbP⟩, hBudSum⟩ := hcallees
            obtain ⟨hrSmem, hrSsym⟩ := recOf_mem hrcS
            obtain ⟨hrMmem, hrMsym⟩ := recOf_mem hrcM
            obtain ⟨hrPmem, hrPsym⟩ := recOf_mem hrcP
            have hEshift : eShift = #[] := by unfold callArgsIs at haShift; simp only [Bool.and_eq_true, Array.isEmpty_iff] at haShift; exact haShift.1
            subst hEshift
            have hAshift : ∃ o0 o1, aShift = #[o0, o1] ∧ o0.value = 1 ∧ o1.value = vB1 := by
              unfold callArgsIs at haShift
              rcases aShift with ⟨l⟩; cases l with
              | nil => simp at haShift
              | cons o0 t => cases t with
                | nil => simp at haShift
                | cons o1 t2 => cases t2 with
                  | cons _ _ => simp at haShift
                  | nil =>
                    simp only [Array.isEmpty_empty, Bool.true_and, List.map_cons, List.map_nil,
                      beq_iff_eq, List.cons.injEq, and_true] at haShift
                    exact ⟨o0, o1, rfl, haShift.1, haShift.2⟩
            have hEmask : eMask = #[] := by unfold callArgsIs at haMask; simp only [Bool.and_eq_true, Array.isEmpty_iff] at haMask; exact haMask.1
            subst hEmask
            have hAmask : ∃ o0, aMask = #[o0] ∧ o0.value = vB2 := by
              unfold callArgsIs at haMask
              rcases aMask with ⟨l⟩; cases l with
              | nil => simp at haMask
              | cons o0 t => cases t with
                | cons _ _ => simp at haMask
                | nil =>
                  simp only [Array.isEmpty_empty, Bool.true_and, List.map_cons, List.map_nil,
                    beq_iff_eq, List.cons.injEq, and_true] at haMask
                  exact ⟨o0, rfl, haMask⟩
            have hEpack : ePack = #[] := by unfold callArgsIs at haPack; simp only [Bool.and_eq_true, Array.isEmpty_iff] at haPack; exact haPack.1
            subst hEpack
            have hApack : ∃ o0, aPack = #[o0] ∧ o0.value = 2 := by
              unfold callArgsIs at haPack
              rcases aPack with ⟨l⟩; cases l with
              | nil => simp at haPack
              | cons o0 t => cases t with
                | cons _ _ => simp at haPack
                | nil =>
                  simp only [Array.isEmpty_empty, Bool.true_and, List.map_cons, List.map_nil,
                    beq_iff_eq, List.cons.injEq, and_true] at haPack
                  exact ⟨o0, rfl, haPack⟩
            obtain ⟨oS0, oS1, rfl, hoS0, hoS1⟩ := hAshift
            obtain ⟨oM0, rfl, hoM0⟩ := hAmask
            obtain ⟨oP0, rfl, hoP0⟩ := hApack
            obtain ⟨fU, env0', prevU, huf, hfUParams, hbU0_find, hb1Phis, hp', hr'⟩ :=
              uSingleBlock_enter huSingle hrun
            have hfits0 : (Fe.Sonatina.H.Val.ptr eTmp.block 0).fitsIn S.module.structs (.objRef (.struct wName)) = true := by
              simp [Fe.Sonatina.H.Val.fitsIn]
            have hfits1 : (Fe.Sonatina.H.Val.int 256 offU).fitsIn S.module.structs (.int 256) = true := by
              simpa [Fe.Sonatina.H.Val.fitsIn] using hoff
            have hfits2 : (Fe.Sonatina.H.Val.int bits valU).fitsIn S.module.structs (.int bits) = true := by
              simpa [Fe.Sonatina.H.Val.fitsIn] using hval
            simp only [bindVals, List.length_cons, List.length_nil, beq_self_eq_true,
              List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
              hfits0, hfits1, hfits2, Bool.and_self, ↓reduceIte, List.foldl_cons, List.foldl_nil,
              Option.some.injEq] at hp'
            subst hp'
            set env0 : HEnv := ((({} : HEnv).insert vObj (.ptr eTmp.block 0)).insert vOff (.int 256 offU)).insert vVal (.int bits valU)
            focus
                    have hsz3 : 3 ≤ b.values.size := inputsAre3_values_size hbInp3
                    set fr0 : Frame := { func := setN, body := b, block := 0, stmt := 0, env := (((Array.replicate b.values.size none).setIfInBounds 0 (some (.ref (.cell eTmp.cell [])))).setIfInBounds 1 (some (.int offU))).setIfInBounds 2 (some (.int valU)), roots := #[], borrows := #[], pending := none, sessions := #[], flags := #[], work := [] }
                    have hentSet : EnterOk P (specHost regionLen creations) I setN
                        #[.ref (.cell eTmp.cell []), .int offU, .int valU] #[] s w fr0 s w :=
                      enter_inputsAre3 hbodyN hbEnt hbPC hbInp3 ⟨vInfo0, hv0_, by simp [ht0_]⟩ hsz3 hbNoFl hbRoots
                    have hnb0_stmt : ∀ (k : Nat) st, nb0.statements.toList[k]? = some st → nb0.statements[k]? = some st := by
                      intro k st hk; rw [← Array.getElem?_toList]; exact hk
                    have hfr0_sz : fr0.env.size = b.values.size := by simp [fr0]
                    have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell eTmp.cell []))) := by
                      simp [fr0, show 0 < b.values.size by omega]
                    have hfr0_1 : fr0.env[1]? = some (some (.int offU)) := by
                      simp [fr0, show 1 < b.values.size by omega]
                    have hfr0_2 : fr0.env[2]? = some (some (.int valU)) := by
                      simp [fr0, show 2 < b.values.size by omega]
                    have hNoFlUpd : ∀ (fr : Frame) (ev : DropPoint), fr.body = b → (fr.applyFlags ev : InterpM Env World Frame) = pure fr :=
                      fun fr ev hfb => by rw [← hfb] at hbNoFl; exact applyFlags_eq (simpleNoFlags_noFlags hbNoFl) ev
                    have hbodyMain : ∀ {bo : BOut} (hbm : ExecBodyM S I M env0 b1.body hs bo),
                        (∀ envF hsF, bo = .cont envF hsF →
                          ∃ G' s' w', ∃ (newVal : Nat), G ≤ G' ∧ G'.spent ≤ G.spent + myBudget ∧
                            s.cells.size ≤ s'.cells.size ∧
                            (∀ id, id < s.cells.size → id ≠ eTmp.cell → (id ∈ G.frozen ∨ ¬ ∃ e ∈ G.objs, e.cell = id) →
                              s'.cells[id]? = s.cells[id]?) ∧
                            (∀ e ∈ G'.objs, e.cell < s.cells.size → ∃ e' ∈ G.objs, e'.cell = e.cell) ∧
                            (∀ id, id < s.cells.size → ∀ x, s.cells[id]? = some (some x) → ∃ x', s'.cells[id]? = some (some x')) ∧
                            ReturnsTo P (specHost regionLen creations) I setN
                              #[.ref (.cell eTmp.cell []), .int offU, .int valU] #[] rest s w .unit s' w' ∧
                            newVal < 2 ^ 256 ∧
                            s'.cells[eTmp.cell]? = some (some (.agg #[.int newVal])) ∧
                            StRel G' s' w' hsF) ∧
                        (∀ out, bo = .halt out → QuietB rest →
                          ∃ e, ExitsWith P (specHost regionLen creations) I setN
                            #[.ref (.cell eTmp.cell []), .int offU, .int valU] #[] rest s w e ∧ OutMatches out e) := by
                      intro bo hbm
                      rw [hb1Body] at hbm
                      have hAt0 : AtStmt fr0 nb0 ⟨sid0, .define vB1 (.const cb1)⟩ :=
                        ⟨simpleNoFlags_noFlags hbNoFl, hnb0, hnb0_stmt 0 _ (by rw [hnb0Stmts]; rfl), rfl⟩
                      have hS0 := step_define_constU256 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                        (s := s) (w := w) hAt0 hcb1 (by rw [hfr0_sz]; exact hvB1Lt)
                      set fr1 := (fr0.setVal vB1 (.int bits)).succ
                      have hfr1_sz : fr1.env.size = b.values.size := by simp [fr1, fr0]
                      have hfr1_0 : fr1.env[0]? = some (some (.ref (.cell eTmp.cell []))) := by
                        simpa [fr1, setVal_env_ne hvB1_0.symm] using hfr0_0
                      have hfr1_1 : fr1.env[1]? = some (some (.int offU)) := by
                        simpa [fr1, setVal_env_ne hvB1_1.symm] using hfr0_1
                      have hfr1_2 : fr1.env[2]? = some (some (.int valU)) := by
                        simpa [fr1, setVal_env_ne hvB1_2.symm] using hfr0_2
                      have hfr1_B1 : fr1.env[vB1]? = some (some (.int bits)) := by
                        simpa [fr1] using setVal_env_self (fr := fr0) (v := vB1) (x := .int bits) (by rw [hfr0_sz]; exact hvB1Lt)
                      have hAt1 : AtStmt fr1 nb0 ⟨sid1, .define vSh0 (.call cs1 gShiftN #[oS0, oS1] #[])⟩ :=
                        ⟨simpleNoFlags_noFlags hbNoFl, hnb0, hnb0_stmt 1 _ (by rw [hnb0Stmts]; rfl), rfl⟩
                      have hArgs1N : (#[oS0, oS1] : Array Operand).mapM (fun o => fr1.value o.value) =
                          (pure #[.int offU, .int bits] : InterpM Env World (Array Value)) := by
                        exact array_mapM_pure2 (by simp [Frame.value, hoS0, hfr1_1]) (by simp [Frame.value, hoS1, hfr1_B1])
                      have hArgs1U : ([Fe.Sonatina.Operand.var vOff, .imm 256 bits]).mapM (evalOp env0) =
                          some [.int 256 offU, .int 256 bits] := by
                        simp only [List.mapM_cons, List.mapM_nil, evalOp, env0, env_get_insert_ne hvOffVal.symm, Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]
                      have hCall1 := execBodyM_call hArgs1U hbm
                      have hG1_rel : StRel (G.forCall (eTmp.cell :: G.frozen) hs.heapReq) s w hs :=
                        StRel.forCallFrozen (eTmp.cell :: G.frozen) hrel
                      have hG1_bud : budgetOf B rShift.symbol > 0 →
                          (G.forCall (eTmp.cell :: G.frozen) hs.heapReq).req0 +
                          (G.forCall (eTmp.cell :: G.frozen) hs.heapReq).spent + budgetOf B rShift.symbol < heapBudget := by
                        intro hpos
                        have hreq := hrel.req
                        have hbm' := hbud (by rw [hrSsym] at hpos; omega)
                        simp only [W.forCall]; rw [hrSsym]; omega
                      have hAR1 := argsRelB_u256_2 (G := G.forCall (eTmp.cell :: G.frozen) hs.heapReq) (s := s)
                        (a0 := offU) (a1 := bits) hrSa hrSp hoff (by omega)
                      have hEC1 : (!B.isEmpty = true → ErasedCapsRel P rShift #[.int offU, .int bits]) :=
                        fun _ => erasedCapsRel_ints (by intro i a ha; match i with | 0 => simp at ha; exact ⟨_, ha.symm⟩ | 1 => simp at ha; exact ⟨_, ha.symm⟩ | _ + 2 => simp at ha)
                      rcases hCall1 with ⟨vals1, hs1, env1, hM1, hbv1, hbm1⟩ | ⟨out, rfl, hM1⟩
                      · have hCO1 := hM rShift gShiftN _ _ _ hrSmem hrSf (hrSsym ▸ hM1)
                          (G.forCall (eTmp.cell :: G.frozen) hs.heapReq) s w #[.int offU, .int bits] #[]
                          ({ fr1 with work := [], pending := some ⟨.define vSh0, #[]⟩ } :: rest)
                          hG1_bud hAR1 hEC1 hG1_rel
                        obtain ⟨G1o, vShVal, s1, w1, hG1le, hG1sp, hk1, hRet1, hVr1, hRel1o⟩ := hCO1.1 vals1 hs1 rfl
                        rw [hrSr] at hVr1
                        obtain ⟨shU, hshLt, rfl, hvals1H⟩ := valRel_u256_unpack hVr1
                        cases vals1 with
                        | nil => cases hvals1H
                        | cons hv1 t1 =>
                          cases t1 with
                          | cons _ _ => simp [bindVals] at hbv1
                          | nil =>
                            simp only [List.head?_cons, Option.some.injEq] at hvals1H; subst hvals1H
                            have hfitsSh : (Fe.Sonatina.H.Val.int 256 shU).fitsIn S.module.structs (.int 256) = true := by
                              simpa [Fe.Sonatina.H.Val.fitsIn] using hshLt
                            have hbv1' := bindVals_one hfitsSh hbv1; subst hbv1'
                            set G1 := G.afterCall G1o
                            have hG_le_G1 : G ≤ G1 := W.le_afterCall hG1le
                            have hRel1 : StRel G1 s1 w1 hs1 := StRel.afterCallFrozen hrel hRel1o hG1le.2.2.2.2.1
                            have hG1_spent : G1.spent ≤ G.spent + budgetOf B gShiftU := by
                              simp only [G1, W.afterCall, W.forCall] at hG1sp ⊢; rw [hrSsym] at hG1sp; omega
                            have heTmp1 : eTmp ∈ G1.objs := hG_le_G1.1 eTmp heTmp
                            have hcTmpLt : eTmp.cell < s.cells.size := (Array.getElem?_eq_some_iff.mp hcell).1
                            have hcell1 : s1.cells[eTmp.cell]? = some (some (.agg #[.int curVal])) := by
                              rw [hk1.2.1 eTmp.cell hcTmpLt (.inl (List.mem_cons_self ..))]; exact hcell
                            have hS1 := steps_call_body_define hAt1 hArgs1N hbS (by rw [hfr1_sz]; exact hvSh0Lt) rfl hRet1
                            set fr2 := (fr1.setVal vSh0 (.int shU)).succ
                            have hAt2 : AtStmt fr2 nb0 ⟨sid2, .define vShN (.forward fSh)⟩ :=
                              ⟨simpleNoFlags_noFlags hbNoFl, hnb0, hnb0_stmt 2 _ (by rw [hnb0Stmts]; rfl), rfl⟩
                            have hfr2_Sh0 : fr2.env[fSh.value]? = some (some (.int shU)) := by
                              rw [hfSh]; simpa [fr2] using setVal_env_self (fr := fr1) (v := vSh0) (x := .int shU) (by rw [hfr1_sz]; exact hvSh0Lt)
                            have hS2 := step_define_fwd (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                              (s := s1) (w := w1) hAt2 hfr2_Sh0 (by simp [fr2, fr1, fr0]; omega)
                            set fr3 := (fr2.setVal vShN (.int shU)).succ
                            have hAt3 : AtStmt fr3 nb0 ⟨sid3, .define vB2 (.const cb2)⟩ :=
                              ⟨simpleNoFlags_noFlags hbNoFl, hnb0, hnb0_stmt 3 _ (by rw [hnb0Stmts]; rfl), rfl⟩
                            have hS3 := step_define_constU256 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                              (s := s1) (w := w1) hAt3 hcb2 (by simp [fr3, fr2, fr1, fr0]; omega)
                            set fr4 := (fr3.setVal vB2 (.int bits)).succ
                            have hfr4_0 : fr4.env[0]? = some (some (.ref (.cell eTmp.cell []))) := by
                              simp only [fr4, fr3, fr2, succ_setVal_env_ne _ hvB2_0.symm, succ_setVal_env_ne _ hvShN_0.symm,
                                succ_setVal_env_ne _ hvSh0_0.symm, hfr1_0]
                            have hfr4_2 : fr4.env[2]? = some (some (.int valU)) := by
                              simp only [fr4, fr3, fr2, succ_setVal_env_ne _ hvB2_2.symm, succ_setVal_env_ne _ hvShN_2.symm,
                                succ_setVal_env_ne _ hvSh0_2.symm, hfr1_2]
                            have hfr4_ShN : fr4.env[vShN]? = some (some (.int shU)) := by
                              rw [show fr4.env[vShN]? = fr3.env[vShN]? from succ_setVal_env_ne _ hvShN_B2]
                              simpa [fr3] using setVal_env_self (fr := fr2) (v := vShN) (x := .int shU) (by simp [fr2, fr1, fr0]; omega)
                            have hfr4_B2 : fr4.env[vB2]? = some (some (.int bits)) := by
                              simpa [fr4] using setVal_env_self (fr := fr3) (v := vB2) (x := .int bits) (by simp [fr3, fr2, fr1, fr0]; omega)
                            have hfr4_b : fr4.body = b := rfl
                            have hfr4_bl : fr4.block = 0 := rfl
                            have hfr4_st : fr4.stmt = 4 := rfl
                            have hfr4_w : fr4.work = [] := rfl
                            have hfr4_sz : fr4.env.size = b.values.size := by simp [fr4, fr3, fr2, fr1, hfr0_sz]
                            have hfr4_pend : fr4.pending = none := rfl
                            have hfr4_borrows : fr4.borrows = #[] := rfl
                            have hfr4_sess : fr4.sessions = #[] := rfl
                            have hS0_4 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr4 :: rest⟩ s1 w1 :=
                              hS0.trans (hS1.trans (hS2.trans hS3))
                            clear_value fr4
                            have hAt4 : AtStmt fr4 nb0 ⟨sid4, .define vFmN (.call cs4 gMaskN #[oM0] #[])⟩ :=
                              mkAtStmt (hfr4_b) (hfr4_bl) (hfr4_st) (hfr4_w) (simpleNoFlags_noFlags hbNoFl) hnb0 (hnb0_stmt 4 _ (by rw [hnb0Stmts]; rfl))
                            have hArgs2N : (#[oM0] : Array Operand).mapM (fun o => fr4.value o.value) =
                                (pure #[.int bits] : InterpM Env World (Array Value)) := by
                              exact array_mapM_pure1 (by simp [Frame.value, hoM0, hfr4_B2])
                            have hArgs2U : ([Fe.Sonatina.Operand.imm 256 bits]).mapM (evalOp (env0.insert vSh (.int 256 shU))) =
                                some [.int 256 bits] := by
                              simp [evalOp]
                            have hCall2 := execBodyM_call hArgs2U hbm1
                            have hG2_rel : StRel (G1.forCall (eTmp.cell :: G1.frozen) hs1.heapReq) s1 w1 hs1 :=
                              StRel.forCallFrozen (eTmp.cell :: G1.frozen) hRel1
                            have hG2_bud : budgetOf B rMask.symbol > 0 →
                                (G1.forCall (eTmp.cell :: G1.frozen) hs1.heapReq).req0 +
                                (G1.forCall (eTmp.cell :: G1.frozen) hs1.heapReq).spent + budgetOf B rMask.symbol < heapBudget := by
                              intro hpos
                              have hreq := hRel1.req
                              have hbm' := hbud (by rw [hrMsym] at hpos; omega)
                              simp only [W.forCall]; rw [hrMsym]; have := hG_le_G1.2.2.2.2.1; omega
                            have hAR2 := argsRelB_word_1 (G := G1.forCall (eTmp.cell :: G1.frozen) hs1.heapReq) (s := s1)
                              (a0 := bits) hrMa hrMp (by decide) (by omega)
                            have hEC2 : (!B.isEmpty = true → ErasedCapsRel P rMask #[.int bits]) :=
                              fun _ => erasedCapsRel_ints (by intro i a ha; match i with | 0 => simp at ha; exact ⟨_, ha.symm⟩ | _ + 1 => simp at ha)
                            rcases hCall2 with ⟨vals2, hs2, env2, hM2, hbv2, hbm2⟩ | ⟨out, rfl, hM2⟩
                            · have hCO2 := hM rMask gMaskN _ _ _ hrMmem hrMf (hrMsym ▸ hM2)
                                (G1.forCall (eTmp.cell :: G1.frozen) hs1.heapReq) s1 w1 #[.int bits] #[]
                                ({ fr4 with work := [], pending := some ⟨.define vFmN, #[]⟩ } :: rest)
                                hG2_bud hAR2 hEC2 hG2_rel
                              obtain ⟨G2o, vFmVal, s2, w2, hG2le, hG2sp, hk2, hRet2, hVr2, hRel2o⟩ := hCO2.1 vals2 hs2 rfl
                              rw [hrMr] at hVr2
                              obtain ⟨fmU, hfmLt, rfl, hvals2H⟩ := valRel_u256_unpack hVr2
                              cases vals2 with
                              | nil => cases hvals2H
                              | cons hv2 t2 =>
                                cases t2 with
                                | cons _ _ => simp [bindVals] at hbv2
                                | nil =>
                                  simp only [List.head?_cons, Option.some.injEq] at hvals2H; subst hvals2H
                                  have hfitsFm : (Fe.Sonatina.H.Val.int 256 fmU).fitsIn S.module.structs (.int 256) = true := by
                                    simpa [Fe.Sonatina.H.Val.fitsIn] using hfmLt
                                  have hbv2' := bindVals_one hfitsFm hbv2; subst hbv2'
                                  set G2 := G1.afterCall G2o
                                  have hG1_le_G2 : G1 ≤ G2 := W.le_afterCall hG2le
                                  have hRel2 : StRel G2 s2 w2 hs2 := StRel.afterCallFrozen hRel1 hRel2o hG2le.2.2.2.2.1
                                  have hG2_spent : G2.spent ≤ G.spent + budgetOf B gShiftU + budgetOf B gMaskU := by
                                    simp only [G2, W.afterCall, W.forCall] at hG2sp ⊢; rw [hrMsym] at hG2sp; omega
                                  have heTmp2 : eTmp ∈ G2.objs := hG1_le_G2.1 eTmp heTmp1
                                  have hcTmpLt1 : eTmp.cell < s1.cells.size := (Array.getElem?_eq_some_iff.mp hcell1).1
                                  have hcell2 : s2.cells[eTmp.cell]? = some (some (.agg #[.int curVal])) := by
                                    rw [hk2.2.1 eTmp.cell hcTmpLt1 (.inl (List.mem_cons_self ..))]; exact hcell1
                                  set envU2 := (env0.insert vSh (.int 256 shU)).insert vFm (.int 256 fmU)
                                  set maskU := Fe.Sonatina.BinOp.shl.eval 256 shU fmU
                                  have hMaskLt : maskU < 2 ^ 256 := by
                                    simp only [maskU, Fe.Sonatina.BinOp.eval]; split
                                    · decide
                                    · exact Nat.mod_lt _ (by decide : 0 < 2 ^ 256)
                                  have hStepU2 : stepInst S.ctx I envU2 hs2
                                      (.base (.bin .shl (.var vSh) (.var vFm))) = .ok [.int 256 maskU] hs2 := by
                                    have hEvSh : evalOp envU2 (.var vSh) = some (.int 256 shU) := by simp only [evalOp, envU2, env_get_insert_ne hvShFm.symm, Std.TreeMap.getElem?_insert_self]
                                    have hEvFm : evalOp envU2 (.var vFm) = some (.int 256 fmU) := by simp only [evalOp, envU2, Std.TreeMap.getElem?_insert_self]
                                    simp [stepInst, hEvSh, hEvFm, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, maskU]
                                  obtain ⟨envU3, hbvU3, hbm3⟩ := execBodyM_step_ok hStepU2 ⟨by simp, by simp, by simp, by simp⟩ hbm2
                                  have hfitsMask : (Fe.Sonatina.H.Val.int 256 maskU).fitsIn S.module.structs (.int 256) = true := by
                                    simpa [Fe.Sonatina.H.Val.fitsIn] using hMaskLt
                                  have henvU3 := bindVals_one hfitsMask hbvU3
                                  have hStepU3 : stepInst S.ctx I envU3 hs2
                                      (.objProj (.struct wName) (.var vObj) [.imm 256 0]) = .ok [.ptr eTmp.block 0] hs2 := by
                                    have hEvObj : evalOp envU3 (.var vObj) = some (.ptr eTmp.block 0) := by
                                      rw [henvU3]; simp only [evalOp, envU2, env0, env_get_insert_ne hvObjM.symm, env_get_insert_ne hvObjFm.symm,
                                        env_get_insert_ne hvObjSh.symm, env_get_insert_ne hvObjVal.symm, env_get_insert_ne hvObjOff.symm,
                                        Std.TreeMap.getElem?_insert_self]
                                    simp [stepInst, HSection.ctx, hEvObj, show [Fe.Sonatina.Operand.imm 256 0].mapM (evalOp _) = some [.int 256 0] from rfl, hwGep, Fe.Sonatina.H.Val.isScalar]
                                  obtain ⟨envU4, hbvU4, hbm4⟩ := execBodyM_step_ok hStepU3 ⟨by simp, by simp, by simp, by simp⟩ hbm3
                                  have hfitsP0 : (Fe.Sonatina.H.Val.ptr eTmp.block 0).fitsIn S.module.structs (.objRef (.int 256)) = true := by
                                    simp [Fe.Sonatina.H.Val.fitsIn]
                                  have henvU4 := bindVals_one hfitsP0 hbvU4
                                  obtain ⟨hcurNN, hcurLt, hwr2, hrange2, hload2⟩ :=
                                    StRel.loadSingleWordObj hRel2 heTmp2 hcls hty hcell2
                                  set curU := curVal.toNat
                                  have hcurULt : curU < 2 ^ 256 := by omega
                                  have hcurEq : (curU : Int) = curVal := Int.toNat_of_nonneg hcurNN
                                  have hStepU4 : stepInst S.ctx I envU4 hs2
                                      (.objLoad (.int 256) (.var vP0)) = .ok [.int 256 curU] hs2 := by
                                    have hEvP0 : evalOp envU4 (.var vP0) = some (.ptr eTmp.block 0) := by
                                      rw [henvU4]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
                                    have hht256 : Fe.Sonatina.H.Ty.hType S.ctx.structs Fe.Sonatina.H.sizeFuel (.int 256) = true := rfl
                                    have hsz256 : Fe.Sonatina.H.sizeOf S.ctx.structs Fe.Sonatina.H.sizeFuel (.int 256) = some 32 := rfl
                                    simp [stepInst, hEvP0, Fe.Sonatina.H.Val.isScalar, hht256, hsz256,
                                      hrange2, hwr2, Fe.Sonatina.H.State.loadTy, hload2, curU]
                                  obtain ⟨envU5, hbvU5, hbm5⟩ := execBodyM_step_ok hStepU4 ⟨by simp, by simp, by simp, by simp⟩ hbm4
                                  have hfitsCur : (Fe.Sonatina.H.Val.int 256 curU).fitsIn S.module.structs (.int 256) = true := by
                                    simpa [Fe.Sonatina.H.Val.fitsIn] using hcurULt
                                  have henvU5 := bindVals_one hfitsCur hbvU5
                                  set notMU := (2 ^ 256 - 1) - maskU
                                  have hNotMLt : notMU < 2 ^ 256 := by omega
                                  have hStepU5 : stepInst S.ctx I envU5 hs2
                                      (.base (.not (.var vMask))) = .ok [.int 256 notMU] hs2 := by
                                    have hEvM : evalOp envU5 (.var vMask) = some (.int 256 maskU) := by
                                      rw [henvU5, henvU4, henvU3]; simp only [evalOp, env_get_insert_ne hvMCur.symm, env_get_insert_ne hvMP0.symm, Std.TreeMap.getElem?_insert_self]
                                    simp [stepInst, hEvM, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.bits, notMU]
                                  obtain ⟨envU6, hbvU6, hbm6⟩ := execBodyM_step_ok hStepU5 ⟨by simp, by simp, by simp, by simp⟩ hbm5
                                  have hfitsNotM : (Fe.Sonatina.H.Val.int 256 notMU).fitsIn S.module.structs (.int 256) = true := by
                                    simpa [Fe.Sonatina.H.Val.fitsIn] using hNotMLt
                                  have henvU6 := bindVals_one hfitsNotM hbvU6
                                  set clrU := Fe.Sonatina.BinOp.and.eval 256 curU notMU
                                  have hClrLt : clrU < 2 ^ 256 := Nat.and_lt_two_pow curU hNotMLt
                                  have hStepU6 : stepInst S.ctx I envU6 hs2
                                      (.base (.bin .and (.var vCur) (.var vNotM))) = .ok [.int 256 clrU] hs2 := by
                                    have hEvCur : evalOp envU6 (.var vCur) = some (.int 256 curU) := by
                                      rw [henvU6, henvU5]; simp only [evalOp, env_get_insert_ne hvCurNotM.symm, Std.TreeMap.getElem?_insert_self]
                                    have hEvNotM : evalOp envU6 (.var vNotM) = some (.int 256 notMU) := by
                                      rw [henvU6]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
                                    simp [stepInst, hEvCur, hEvNotM, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, clrU]
                                  obtain ⟨envU7, hbvU7, hbm7⟩ := execBodyM_step_ok hStepU6 ⟨by simp, by simp, by simp, by simp⟩ hbm6
                                  have hfitsClr : (Fe.Sonatina.H.Val.int 256 clrU).fitsIn S.module.structs (.int 256) = true := by
                                    simpa [Fe.Sonatina.H.Val.fitsIn] using hClrLt
                                  have henvU7 := bindVals_one hfitsClr hbvU7
                                  have hS4 := steps_call_body_define hAt4 hArgs2N hbM (by simp [hfr4_sz]; omega) hfr4_pend hRet2
                                  set fr5 := (fr4.setVal vFmN (.int fmU)).succ
                                  have hAt5 : AtStmt fr5 nb0 ⟨sid5, .define vM0 (.binary .shl opFm opSh1)⟩ :=
                                    mkAtStmt (by simp [fr5, hfr4_b]) (by simp [fr5, hfr4_bl]) (by simp [fr5, hfr4_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb0 (hnb0_stmt 5 _ (by rw [hnb0Stmts]; rfl))
                                  have hfr5_Fm : fr5.env[opFm.value]? = some (some (.int fmU)) := by
                                    rw [hopFm]; simpa [fr5] using setVal_env_self (fr := fr4) (v := vFmN) (x := .int fmU) (by simp [hfr4_sz]; omega)
                                  have hfr5_Sh : fr5.env[opSh1.value]? = some (some (.int shU)) := by
                                    rw [hopSh1, show fr5.env[vShN]? = fr4.env[vShN]? from succ_setVal_env_ne _ hvShN_Fm]; exact hfr4_ShN
                                  have hS5 := (step_define_binU256 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                    (bop := .shl) (s := s2) (w := w2) hAt5 rfl (by rw [show fr5.body = b by simp [fr5, hfr4_b], hopFm]; exact hU256_Fm) hfmLt hshLt hfr5_Fm hfr5_Sh
                                    (by simp [fr5, hfr4_sz]; omega)).2
                                  set fr6 := (fr5.setVal vM0 (.int maskU)).succ
                                  have hAt6 : AtStmt fr6 nb0 ⟨sid6, .define vMN (.forward fM)⟩ :=
                                    mkAtStmt (by simp [fr6, fr5, hfr4_b]) (by simp [fr6, fr5, hfr4_bl]) (by simp [fr6, fr5, hfr4_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb0 (hnb0_stmt 6 _ (by rw [hnb0Stmts]; rfl))
                                  have hfr6_M0 : fr6.env[fM.value]? = some (some (.int maskU)) := by
                                    rw [hfM]; simpa [fr6] using setVal_env_self (fr := fr5) (v := vM0) (x := .int maskU) (by simp [fr5, hfr4_sz]; omega)
                                  have hS6 := step_define_fwd (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                    (s := s2) (w := w2) hAt6 hfr6_M0 (by simp [fr6, fr5, hfr4_sz]; omega)
                                  set fr7 := (fr6.setVal vMN (.int maskU)).succ
                                  have hfr7_0 : fr7.env[0]? = some (some (.ref (.cell eTmp.cell []))) := by
                                    simp only [fr7, fr6, fr5, succ_setVal_env_ne _ hvMN_0.symm, succ_setVal_env_ne _ hvM0_0.symm,
                                      succ_setVal_env_ne _ hvFm_0.symm, hfr4_0]
                                  have hfr7_2 : fr7.env[2]? = some (some (.int valU)) := by
                                    simp only [fr7, fr6, fr5, succ_setVal_env_ne _ hvMN_2.symm, succ_setVal_env_ne _ hvM0_2.symm,
                                      succ_setVal_env_ne _ hvFm_2.symm, hfr4_2]
                                  have hfr7_Sh : fr7.env[vShN]? = some (some (.int shU)) := by
                                    simp only [fr7, fr6, fr5, succ_setVal_env_ne _ hvShN_M, succ_setVal_env_ne _ hvShN_M0,
                                      succ_setVal_env_ne _ hvShN_Fm, hfr4_ShN]
                                  have hfr7_M : fr7.env[vMN]? = some (some (.int maskU)) := by
                                    simpa [fr7] using setVal_env_self (fr := fr6) (v := vMN) (x := .int maskU) (by simp [fr6, fr5, hfr4_sz]; omega)
                                  rcases plLd with ⟨plLdB, plLdP, plLdT⟩
                                  have hplLdBase' := pb_eq_cap0 hplLdBase; have hplLdPath' := path_eq_f0 hplLdPath; subst hplLdBase' hplLdPath'
                                  have hfr7_b : fr7.body = b := by simp [fr7, fr6, fr5, hfr4_b]
                                  have hfr7_bl : fr7.block = 0 := by simp [fr7, fr6, fr5, hfr4_bl]
                                  have hfr7_st : fr7.stmt = 7 := by simp [fr7, fr6, fr5, hfr4_st]
                                  have hfr7_w : fr7.work = [] := rfl
                                  have hfr7_sz : fr7.env.size = b.values.size := by simp [fr7, fr6, fr5, hfr4_sz]
                                  have hfr7_pend : fr7.pending = none := hfr4_pend
                                  have hfr7_borrows : fr7.borrows = #[] := hfr4_borrows
                                  have hfr7_sess : fr7.sessions = #[] := hfr4_sess
                                  have hS0_7 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr7 :: rest⟩ s2 w2 :=
                                    hS0_4.trans (hS4.trans (hS5.trans hS6))
                                  clear_value fr7
                                  have hAt7 : AtStmt fr7 nb0 ⟨sid7, .define vCurN (.load ⟨.capabilityTarget 0, #[.field 0], plLdT⟩ mdLd)⟩ :=
                                    mkAtStmt (hfr7_b) (hfr7_bl) (hfr7_st) (hfr7_w) (simpleNoFlags_noFlags hbNoFl) hnb0 (hnb0_stmt 7 _ (by rw [hnb0Stmts]; rfl))
                                  have hS7 : Steps P (specHost regionLen creations) I ⟨fr7 :: rest⟩ s2 w2
                                      ⟨(fr7.setVal vCurN (.int curU)).succ :: rest⟩ s2 w2 := by
                                    have hstTy : (stepTy P wordTy (.field 0) : InterpM Env World TypeId) = pure f0W.ty :=
                                      stepTy_field hwsW (by rw [fieldTys, hwkW]; simp)
                                    have hget : (Value.agg #[.int curVal]).get [.field 0] = .ok (.int curU) := by
                                      simp [Value.get, hcurEq]
                                    have h1 : StepTo P (specHost regionLen creations) I ⟨fr7 :: rest⟩ s2 w2
                                        ⟨{ fr7 with work := [.walk (.cell eTmp.cell []) wordTy [.field 0] (.load vCurN plLdT)] } :: rest⟩ s2 w2 := by
                                      unfold StepTo; rw [step_atStmt P _ hAt7]
                                      simp [execStatement, statementWork, placeBase, Frame.value, hfr7_0,
                                        Frame.valueTy, hfr7_b, hv0_, selectAccess, expectSome_some, pure_bind,
                                        typeInfo, ht0_, hk0_, pinRef]
                                    have h2 : StepTo P (specHost regionLen creations) I
                                        ⟨{ fr7 with work := [.walk (.cell eTmp.cell []) wordTy [.field 0] (.load vCurN plLdT)] } :: rest⟩ s2 w2
                                        ⟨{ fr7 with work := [.define vCurN (.int curU)] } :: rest⟩ s2 w2 := by
                                      unfold StepTo
                                      simp only [Sem.step, hAt7.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep,
                                        hstTy, typeInfo, hwsW, pinRef, afterPlace, loadRef, List.nil_append,
                                        StateT.run_map, StateT.run_bind, readCell_run hcell2 hget, pure_bind]
                                      rfl
                                    exact .step h1 (.step h2 (.single (stepTo_define P _ I hAt7.flags hAt7.block hAt7.stmt rfl (by simp [hfr7_sz]; omega))))
                                  set fr8 := (fr7.setVal vCurN (.int curU)).succ
                                  have hAt8 : AtStmt fr8 nb0 ⟨sid8, .define vNotMN (.unary .bitNot opM1)⟩ :=
                                    mkAtStmt (by simp [fr8, hfr7_b]) (by simp [fr8, hfr7_bl]) (by simp [fr8, hfr7_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb0 (hnb0_stmt 8 _ (by rw [hnb0Stmts]; rfl))
                                  have hfr8_M : fr8.env[opM1.value]? = some (some (.int maskU)) := by
                                    rw [hopM1, show fr8.env[vMN]? = fr7.env[vMN]? from succ_setVal_env_ne _ hvMN_Cur]; exact hfr7_M
                                  have hS8 := (step_define_bitNot256 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                    (s := s2) (w := w2) hAt8 (by rw [show fr8.body = b by simp [fr8, hfr7_b], hopM1]; exact hU256_MN) hMaskLt hfr8_M
                                    (by simp [fr8, hfr7_sz]; omega)).2
                                  set fr9 := (fr8.setVal vNotMN (.int notMU)).succ
                                  have hAt9 : AtStmt fr9 nb0 ⟨sid9, .define vClrN (.binary .bitAnd opCur opNotM)⟩ :=
                                    mkAtStmt (by simp [fr9, fr8, hfr7_b]) (by simp [fr9, fr8, hfr7_bl]) (by simp [fr9, fr8, hfr7_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb0 (hnb0_stmt 9 _ (by rw [hnb0Stmts]; rfl))
                                  have hfr9_Cur : fr9.env[opCur.value]? = some (some (.int curU)) := by
                                    rw [hopCur, show fr9.env[vCurN]? = fr8.env[vCurN]? from succ_setVal_env_ne _ hvCur_NotM]
                                    simpa [fr8] using setVal_env_self (fr := fr7) (v := vCurN) (x := .int curU) (by simp [hfr7_sz]; omega)
                                  have hfr9_NotM : fr9.env[opNotM.value]? = some (some (.int notMU)) := by
                                    rw [hopNotM]; simpa [fr9] using setVal_env_self (fr := fr8) (v := vNotMN) (x := .int notMU) (by simp [fr8, hfr7_sz]; omega)
                                  have hS9 := (step_define_binU256 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                    (bop := .and) (s := s2) (w := w2) hAt9 rfl (by rw [show fr9.body = b by simp [fr9, fr8, hfr7_b], hopCur]; exact hU256_Cur) hcurULt hNotMLt hfr9_Cur hfr9_NotM
                                    (by simp [fr9, fr8, hfr7_sz]; omega)).2
                                  set fr10 := (fr9.setVal vClrN (.int clrU)).succ
                                  have hfr10_0 : fr10.env[0]? = some (some (.ref (.cell eTmp.cell []))) := by
                                    simp only [fr10, fr9, fr8, succ_setVal_env_ne _ hvClr_0.symm, succ_setVal_env_ne _ hvNotM_0.symm,
                                      succ_setVal_env_ne _ hvCur_0.symm, hfr7_0]
                                  have hfr10_2 : fr10.env[2]? = some (some (.int valU)) := by
                                    simp only [fr10, fr9, fr8, succ_setVal_env_ne _ hvClr_2.symm, succ_setVal_env_ne _ hvNotM_2.symm,
                                      succ_setVal_env_ne _ hvCur_2.symm, hfr7_2]
                                  have hfr10_Sh : fr10.env[vShN]? = some (some (.int shU)) := by
                                    simp only [fr10, fr9, fr8, succ_setVal_env_ne _ hvShN_Clr, succ_setVal_env_ne _ hvShN_NotM,
                                      succ_setVal_env_ne _ hvShN_Cur, hfr7_Sh]
                                  have hfr10_M : fr10.env[vMN]? = some (some (.int maskU)) := by
                                    simp only [fr10, fr9, fr8, succ_setVal_env_ne _ hvMN_Clr, succ_setVal_env_ne _ hvMN_NotM,
                                      succ_setVal_env_ne _ hvMN_Cur, hfr7_M]
                                  have hfr10_Clr : fr10.env[vClrN]? = some (some (.int clrU)) := by
                                    simpa [fr10] using setVal_env_self (fr := fr9) (v := vClrN) (x := .int clrU) (by simp [fr9, fr8, hfr7_sz]; omega)
                                  have hfr10_b : fr10.body = b := by simp [fr10, fr9, fr8, hfr7_b]
                                  have hfr10_bl : fr10.block = 0 := by simp [fr10, fr9, fr8, hfr7_bl]
                                  have hfr10_st : fr10.stmt = 10 := by simp [fr10, fr9, fr8, hfr7_st]
                                  have hfr10_w : fr10.work = [] := rfl
                                  have hfr10_sz : fr10.env.size = b.values.size := by simp [fr10, fr9, fr8, hfr7_sz]
                                  have hfr10_pend : fr10.pending = none := hfr7_pend
                                  have hfr10_borrows : fr10.borrows = #[] := hfr7_borrows
                                  have hfr10_sess : fr10.sessions = #[] := hfr7_sess
                                  have hS0_10 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr10 :: rest⟩ s2 w2 :=
                                    hS0_7.trans (hS7.trans (hS8.trans hS9))
                                  clear_value fr10
                                  have hAt10 : AtStmt fr10 nb0 ⟨sid10, .define vPkN (.call cs10 gPackN #[oP0] #[])⟩ :=
                                    mkAtStmt (hfr10_b) (hfr10_bl) (hfr10_st) (hfr10_w) (simpleNoFlags_noFlags hbNoFl) hnb0 (hnb0_stmt 10 _ (by rw [hnb0Stmts]; rfl))
                                  have hArgs3N : (#[oP0] : Array Operand).mapM (fun o => fr10.value o.value) =
                                      (pure #[.int valU] : InterpM Env World (Array Value)) := by
                                    exact array_mapM_pure1 (by simp [Frame.value, hoP0, hfr10_2])
                                  have hArgs3U : ([Fe.Sonatina.Operand.var vVal]).mapM (evalOp envU7) =
                                      some [.int bits valU] := by
                                    rw [henvU7, henvU6, henvU5, henvU4, henvU3]
                                    simp only [List.mapM_cons, List.mapM_nil, evalOp, envU2, env0,
                                      env_get_insert_ne hvValClr.symm, env_get_insert_ne hvValNotM.symm,
                                      env_get_insert_ne hvValCur.symm, env_get_insert_ne hvValP0.symm,
                                      env_get_insert_ne hvValM.symm, env_get_insert_ne hvValFm.symm,
                                      env_get_insert_ne hvValSh.symm, Std.TreeMap.getElem?_insert_self,
                                      Bind.bind, Option.bind, Pure.pure]
                                  have hCall3 := execBodyM_call hArgs3U hbm7
                                  have hG3_rel : StRel (G2.forCall (eTmp.cell :: G2.frozen) hs2.heapReq) s2 w2 hs2 :=
                                    StRel.forCallFrozen (eTmp.cell :: G2.frozen) hRel2
                                  have hG3_bud : budgetOf B rPack.symbol > 0 →
                                      (G2.forCall (eTmp.cell :: G2.frozen) hs2.heapReq).req0 +
                                      (G2.forCall (eTmp.cell :: G2.frozen) hs2.heapReq).spent + budgetOf B rPack.symbol < heapBudget := by
                                    intro hpos
                                    have hreq := hRel2.req
                                    have hbm' := hbud (by rw [hrPsym] at hpos; omega)
                                    simp only [W.forCall]; rw [hrPsym]; have := hG1_le_G2.2.2.2.2.1; have := hG_le_G1.2.2.2.2.1; omega
                                  have hAR3 := argsRelB_word_1 (G := G2.forCall (eTmp.cell :: G2.frozen) hs2.heapReq) (s := s2)
                                    (a0 := valU) hrPa hrPp hbitsNe1 hval
                                  have hEC3 : (!B.isEmpty = true → ErasedCapsRel P rPack #[.int valU]) :=
                                    fun _ => erasedCapsRel_ints (by intro i a ha; match i with | 0 => simp at ha; exact ⟨_, ha.symm⟩ | _ + 1 => simp at ha)
                                  rcases hCall3 with ⟨vals3, hs3, env3, hM3, hbv3, hbm8⟩ | ⟨out, rfl, hM3⟩
                                  · have hCO3 := hM rPack gPackN _ _ _ hrPmem hrPf (hrPsym ▸ hM3)
                                      (G2.forCall (eTmp.cell :: G2.frozen) hs2.heapReq) s2 w2 #[.int valU] #[]
                                      ({ fr10 with work := [], pending := some ⟨.define vPkN, #[]⟩ } :: rest)
                                      hG3_bud hAR3 hEC3 hG3_rel
                                    obtain ⟨G3o, vPkVal, s3, w3, hG3le, hG3sp, hk3, hRet3, hVr3, hRel3o⟩ := hCO3.1 vals3 hs3 rfl
                                    rw [hrPr] at hVr3
                                    obtain ⟨pkU, hpkLt, rfl, hvals3H⟩ := valRel_u256_unpack hVr3
                                    cases vals3 with
                                    | nil => cases hvals3H
                                    | cons hv3 t3 =>
                                      cases t3 with
                                      | cons _ _ => simp [bindVals] at hbv3
                                      | nil =>
                                        simp only [List.head?_cons, Option.some.injEq] at hvals3H; subst hvals3H
                                        have hfitsPk : (Fe.Sonatina.H.Val.int 256 pkU).fitsIn S.module.structs (.int 256) = true := by
                                          simpa [Fe.Sonatina.H.Val.fitsIn] using hpkLt
                                        have henv3 := bindVals_one hfitsPk hbv3
                                        set G3 := G2.afterCall G3o
                                        have hG2_le_G3 : G2 ≤ G3 := W.le_afterCall hG3le
                                        have hRel3 : StRel G3 s3 w3 hs3 := StRel.afterCallFrozen hRel2 hRel3o hG3le.2.2.2.2.1
                                        have hG3_spent : G3.spent ≤ G.spent + myBudget := by
                                          simp only [G3, W.afterCall, W.forCall] at hG3sp ⊢; rw [hrPsym] at hG3sp; omega
                                        have heTmp3 : eTmp ∈ G3.objs := hG2_le_G3.1 eTmp heTmp2
                                        have hcTmpLt2 : eTmp.cell < s2.cells.size := (Array.getElem?_eq_some_iff.mp hcell2).1
                                        have hcell3 : s3.cells[eTmp.cell]? = some (some (.agg #[.int curVal])) := by
                                          rw [hk3.2.1 eTmp.cell hcTmpLt2 (.inl (List.mem_cons_self ..))]; exact hcell2
                                        set shVU := Fe.Sonatina.BinOp.shl.eval 256 shU pkU
                                        have hShVLt : shVU < 2 ^ 256 := by
                                          simp only [shVU, Fe.Sonatina.BinOp.eval]; split
                                          · decide
                                          · exact Nat.mod_lt _ (by decide : 0 < 2 ^ 256)
                                        have hStepU8 : stepInst S.ctx I env3 hs3
                                            (.base (.bin .shl (.var vSh) (.var vPk))) = .ok [.int 256 shVU] hs3 := by
                                          have hEvSh : evalOp env3 (.var vSh) = some (.int 256 shU) := by
                                            rw [henv3, henvU7, henvU6, henvU5, henvU4, henvU3]
                                            simp only [evalOp, envU2, env_get_insert_ne hvShPk.symm, env_get_insert_ne hvShClr.symm,
                                              env_get_insert_ne hvShNotM.symm, env_get_insert_ne hvShCur.symm, env_get_insert_ne hvShP0.symm,
                                              env_get_insert_ne hvShM.symm, env_get_insert_ne hvShFm.symm, Std.TreeMap.getElem?_insert_self]
                                          have hEvPk : evalOp env3 (.var vPk) = some (.int 256 pkU) := by
                                            rw [henv3]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
                                          simp [stepInst, hEvSh, hEvPk, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, shVU]
                                        obtain ⟨envU9, hbvU9, hbm9⟩ := execBodyM_step_ok hStepU8 ⟨by simp, by simp, by simp, by simp⟩ hbm8
                                        have hfitsShV : (Fe.Sonatina.H.Val.int 256 shVU).fitsIn S.module.structs (.int 256) = true := by
                                          simpa [Fe.Sonatina.H.Val.fitsIn] using hShVLt
                                        have henvU9 := bindVals_one hfitsShV hbvU9
                                        set mskVU := Fe.Sonatina.BinOp.and.eval 256 shVU maskU
                                        have hMskVLt : mskVU < 2 ^ 256 := Nat.and_lt_two_pow shVU hMaskLt
                                        have hStepU9 : stepInst S.ctx I envU9 hs3
                                            (.base (.bin .and (.var vShV) (.var vMask))) = .ok [.int 256 mskVU] hs3 := by
                                          have hEvShV : evalOp envU9 (.var vShV) = some (.int 256 shVU) := by
                                            rw [henvU9]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
                                          have hEvM : evalOp envU9 (.var vMask) = some (.int 256 maskU) := by
                                            rw [henvU9, henv3, henvU7, henvU6, henvU5, henvU4, henvU3]
                                            simp only [evalOp, env_get_insert_ne hvMShV.symm, env_get_insert_ne hvMPk.symm,
                                              env_get_insert_ne hvMClr.symm, env_get_insert_ne hvMNotM.symm, env_get_insert_ne hvMCur.symm,
                                              env_get_insert_ne hvMP0.symm, Std.TreeMap.getElem?_insert_self]
                                          simp [stepInst, hEvShV, hEvM, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, mskVU]
                                        obtain ⟨envU10, hbvU10, hbm10⟩ := execBodyM_step_ok hStepU9 ⟨by simp, by simp, by simp, by simp⟩ hbm9
                                        have hfitsMskV : (Fe.Sonatina.H.Val.int 256 mskVU).fitsIn S.module.structs (.int 256) = true := by
                                          simpa [Fe.Sonatina.H.Val.fitsIn] using hMskVLt
                                        have henvU10 := bindVals_one hfitsMskV hbvU10
                                        set newU := Fe.Sonatina.BinOp.or.eval 256 clrU mskVU
                                        have hNewLt : newU < 2 ^ 256 := Nat.or_lt_two_pow hClrLt hMskVLt
                                        have hStepU10 : stepInst S.ctx I envU10 hs3
                                            (.base (.bin .or (.var vClr) (.var vMaskedV))) = .ok [.int 256 newU] hs3 := by
                                          have hEvClr : evalOp envU10 (.var vClr) = some (.int 256 clrU) := by
                                            rw [henvU10, henvU9, henv3, henvU7]; simp only [evalOp, env_get_insert_ne hvClrMV.symm, env_get_insert_ne hvClrShV.symm, env_get_insert_ne hvClrPk.symm, Std.TreeMap.getElem?_insert_self]
                                          have hEvMV : evalOp envU10 (.var vMaskedV) = some (.int 256 mskVU) := by
                                            rw [henvU10]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
                                          simp [stepInst, hEvClr, hEvMV, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, newU]
                                        obtain ⟨envU11, hbvU11, hbm11⟩ := execBodyM_step_ok hStepU10 ⟨by simp, by simp, by simp, by simp⟩ hbm10
                                        have hfitsNew : (Fe.Sonatina.H.Val.int 256 newU).fitsIn S.module.structs (.int 256) = true := by
                                          simpa [Fe.Sonatina.H.Val.fitsIn] using hNewLt
                                        have henvU11 := bindVals_one hfitsNew hbvU11
                                        have hStepU11 : stepInst S.ctx I envU11 hs3
                                            (.objProj (.struct wName) (.var vObj) [.imm 256 0]) = .ok [.ptr eTmp.block 0] hs3 := by
                                          have hEvObj : evalOp envU11 (.var vObj) = some (.ptr eTmp.block 0) := by
                                            rw [henvU11, henvU10, henvU9, henv3, henvU7, henvU6, henvU5, henvU4, henvU3]
                                            simp only [evalOp, envU2, env0, env_get_insert_ne hvObjNew.symm, env_get_insert_ne hvObjMV.symm,
                                              env_get_insert_ne hvObjShV.symm, env_get_insert_ne hvObjPk.symm, env_get_insert_ne hvObjClr.symm,
                                              env_get_insert_ne hvObjNotM.symm, env_get_insert_ne hvObjCur.symm, env_get_insert_ne hvObjP0.symm,
                                              env_get_insert_ne hvObjM.symm, env_get_insert_ne hvObjFm.symm, env_get_insert_ne hvObjSh.symm,
                                              env_get_insert_ne hvObjVal.symm, env_get_insert_ne hvObjOff.symm, Std.TreeMap.getElem?_insert_self]
                                          simp [stepInst, HSection.ctx, hEvObj, show [Fe.Sonatina.Operand.imm 256 0].mapM (evalOp _) = some [.int 256 0] from rfl, hwGep, Fe.Sonatina.H.Val.isScalar]
                                        obtain ⟨envU12, hbvU12, hbm12⟩ := execBodyM_step_ok hStepU11 ⟨by simp, by simp, by simp, by simp⟩ hbm11
                                        have hfitsP1 : (Fe.Sonatina.H.Val.ptr eTmp.block 0).fitsIn S.module.structs (.objRef (.int 256)) = true := by
                                          simp [Fe.Sonatina.H.Val.fitsIn]
                                        have henvU12 := bindVals_one hfitsP1 hbvU12
                                        obtain ⟨_, _, _, hrange3, _⟩ := StRel.loadSingleWordObj hRel3 heTmp3 hcls hty hcell3
                                        set hs4 := hs3.write (.at eTmp.block 0) (Fe.Sonatina.H.Val.int 256 newU).cells
                                        have hStepU12 : stepInst S.ctx I envU12 hs3
                                            (.objStore (.int 256) (.var vP1) (.var vNew)) = .ok [] hs4 := by
                                          have hEvP1 : evalOp envU12 (.var vP1) = some (.ptr eTmp.block 0) := by
                                            rw [henvU12]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
                                          have hEvNew : evalOp envU12 (.var vNew) = some (.int 256 newU) := by
                                            rw [henvU12, henvU11]; simp only [evalOp, env_get_insert_ne hvNewP1.symm, Std.TreeMap.getElem?_insert_self]
                                          have hht256 : Fe.Sonatina.H.Ty.hType S.ctx.structs Fe.Sonatina.H.sizeFuel (.int 256) = true := rfl
                                          have hsz256 : Fe.Sonatina.H.sizeOf S.ctx.structs Fe.Sonatina.H.sizeFuel (.int 256) = some 32 := rfl
                                          have hfitsN : (Fe.Sonatina.H.Val.int 256 newU).fitsIn S.ctx.structs (.int 256) = true := by
                                            simpa [Fe.Sonatina.H.Val.fitsIn] using hNewLt
                                          simp [stepInst, hEvP1, hEvNew, Fe.Sonatina.H.Val.isScalar, hht256, hsz256, hfitsN, hrange3, hs4]
                                        obtain ⟨envU13, hbvU13, hbm13⟩ := execBodyM_step_ok hStepU12 ⟨by simp, by simp, by simp, by simp⟩ hbm12
                                        cases hbm13
                                        have hS10 := steps_call_body_define hAt10 hArgs3N hbP (by simp [hfr10_sz]; omega) hfr10_pend hRet3
                                        set fr11 := (fr10.setVal vPkN (.int pkU)).succ
                                        have hAt11 : AtStmt fr11 nb0 ⟨sid11, .define vShVN (.binary .shl opPk opSh2)⟩ :=
                                          mkAtStmt (by simp [fr11, hfr10_b]) (by simp [fr11, hfr10_bl]) (by simp [fr11, hfr10_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb0 (hnb0_stmt 11 _ (by rw [hnb0Stmts]; rfl))
                                        have hfr11_Pk : fr11.env[opPk.value]? = some (some (.int pkU)) := by
                                          rw [hopPk]; simpa [fr11] using setVal_env_self (fr := fr10) (v := vPkN) (x := .int pkU) (by simp [hfr10_sz]; omega)
                                        have hfr11_Sh : fr11.env[opSh2.value]? = some (some (.int shU)) := by
                                          rw [hopSh2, show fr11.env[vShN]? = fr10.env[vShN]? from succ_setVal_env_ne _ hvShN_Pk]; exact hfr10_Sh
                                        have hS11 := (step_define_binU256 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                          (bop := .shl) (s := s3) (w := w3) hAt11 rfl (by rw [show fr11.body = b by simp [fr11, hfr10_b], hopPk]; exact hU256_Pk) hpkLt hshLt hfr11_Pk hfr11_Sh
                                          (by simp [fr11, hfr10_sz]; omega)).2
                                        set fr12 := (fr11.setVal vShVN (.int shVU)).succ
                                        have hAt12 : AtStmt fr12 nb0 ⟨sid12, .define vMskVN (.binary .bitAnd opShV opM2)⟩ :=
                                          mkAtStmt (by simp [fr12, fr11, hfr10_b]) (by simp [fr12, fr11, hfr10_bl]) (by simp [fr12, fr11, hfr10_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb0 (hnb0_stmt 12 _ (by rw [hnb0Stmts]; rfl))
                                        have hfr12_ShV : fr12.env[opShV.value]? = some (some (.int shVU)) := by
                                          rw [hopShV]; simpa [fr12] using setVal_env_self (fr := fr11) (v := vShVN) (x := .int shVU) (by simp [fr11, hfr10_sz]; omega)
                                        have hfr12_M : fr12.env[opM2.value]? = some (some (.int maskU)) := by
                                          rw [hopM2]; simp only [fr12, fr11, succ_setVal_env_ne _ hvMN_ShV, succ_setVal_env_ne _ hvMN_Pk, hfr10_M]
                                        have hS12 := (step_define_binU256 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                          (bop := .and) (s := s3) (w := w3) hAt12 rfl (by rw [show fr12.body = b by simp [fr12, fr11, hfr10_b], hopShV]; exact hU256_ShV) hShVLt hMaskLt hfr12_ShV hfr12_M
                                          (by simp [fr12, fr11, hfr10_sz]; omega)).2
                                        set fr13 := (fr12.setVal vMskVN (.int mskVU)).succ
                                        have hfr13_b : fr13.body = b := by simp [fr13, fr12, fr11, hfr10_b]
                                        have hfr13_bl : fr13.block = 0 := by simp [fr13, fr12, fr11, hfr10_bl]
                                        have hfr13_st : fr13.stmt = 13 := by simp [fr13, fr12, fr11, hfr10_st]
                                        have hfr13_w : fr13.work = [] := rfl
                                        have hfr13_sz : fr13.env.size = b.values.size := by simp [fr13, fr12, fr11, hfr10_sz]
                                        have hfr13_0 : fr13.env[0]? = some (some (.ref (.cell eTmp.cell []))) := by
                                          simp only [fr13, fr12, fr11, succ_setVal_env_ne _ hvMskV_0.symm,
                                            succ_setVal_env_ne _ hvShV_0.symm, succ_setVal_env_ne _ hvPk_0.symm, hfr10_0]
                                        have hfr13_Clr : fr13.env[opClr.value]? = some (some (.int clrU)) := by
                                          rw [hopClr]; simp only [fr13, fr12, fr11, succ_setVal_env_ne _ hvClr_MskV, succ_setVal_env_ne _ hvClr_ShV, succ_setVal_env_ne _ hvClr_Pk, hfr10_Clr]
                                        have hfr13_MskV : fr13.env[opMskV.value]? = some (some (.int mskVU)) := by
                                          rw [hopMskV]; simpa [fr13] using setVal_env_self (fr := fr12) (v := vMskVN) (x := .int mskVU) (by simp [fr12, fr11, hfr10_sz]; omega)
                                        have hfr13_pend : fr13.pending = none := hfr10_pend
                                        have hfr13_borrows : fr13.borrows = #[] := hfr10_borrows
                                        have hfr13_sess : fr13.sessions = #[] := hfr10_sess
                                        have hS0_13 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr13 :: rest⟩ s3 w3 :=
                                          hS0_10.trans (hS10.trans (hS11.trans hS12))
                                        clear_value fr13
                                        have hAt13 : AtStmt fr13 nb0 ⟨sid13, .define vNewN (.binary .bitOr opClr opMskV)⟩ :=
                                          mkAtStmt (hfr13_b) (hfr13_bl) (hfr13_st) (hfr13_w) (simpleNoFlags_noFlags hbNoFl) hnb0 (hnb0_stmt 13 _ (by rw [hnb0Stmts]; rfl))
                                        have hS13 := (step_define_binU256 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                          (bop := .or) (s := s3) (w := w3) hAt13 rfl (by rw [hfr13_b, hopClr]; exact hU256_Clr) hClrLt hMskVLt hfr13_Clr hfr13_MskV
                                          (by simp [hfr13_sz]; omega)).2
                                        set fr14 := (fr13.setVal vNewN (.int newU)).succ
                                        rcases plSt with ⟨plStB, plStP, plStT⟩
                                        have hplStBase' := pb_eq_cap0 hplStBase; have hplStPath' := path_eq_f0 hplStPath; subst hplStBase' hplStPath'
                                        have hAt14 : AtStmt fr14 nb0 ⟨sid14, .store ⟨.capabilityTarget 0, #[.field 0], plStT⟩ svNew⟩ :=
                                          mkAtStmt (by simp [fr14, hfr13_b]) (by simp [fr14, hfr13_bl]) (by simp [fr14, hfr13_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb0 (hnb0_stmt 14 _ (by rw [hnb0Stmts]; rfl))
                                        have hfr14_0 : fr14.env[0]? = some (some (.ref (.cell eTmp.cell []))) := by
                                          simp only [fr14, succ_setVal_env_ne _ hvNew_0.symm, hfr13_0]
                                        have hfr14_New : fr14.env[svNew.value]? = some (some (.int newU)) := by
                                          rw [hsvNew]; simpa [fr14] using setVal_env_self (fr := fr13) (v := vNewN) (x := .int newU) (by simp [hfr13_sz]; omega)
                                        have hS14 := steps_storeCapField0 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                          (s := s3) (w := w3) hAt14 (by rw [show fr14.body = b by simp [fr14, hfr13_b]]; exact hv0_) ht0_ hk0_ hfr14_0 hwsW hwkW hfr14_New hcell3
                                        set s4 := s3.setCell eTmp.cell (.agg #[.int newU])
                                        set fr15 := fr14.succ
                                        have hAt15 : AtStmt fr15 nb0 ⟨sid15, .define vUnit (.const (.value .unit))⟩ :=
                                          mkAtStmt (by simp [fr15, fr14, hfr13_b]) (by simp [fr15, fr14, hfr13_bl]) (by simp [fr15, fr14, hfr13_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb0 (hnb0_stmt 15 _ (by rw [hnb0Stmts]; rfl))
                                        have hS15 := step_define_unit (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                          (s := s4) (w := w3) hAt15 (by simp [fr15, fr14, hfr13_sz]; omega)
                                        set fr16 := (fr15.setVal vUnit .unit).succ
                                        have hAtRet : AtReturn fr16 .unit := by
                                          have hfr16_b : fr16.body = b := by simp [fr16, fr15, fr14, hfr13_b]
                                          have hfr16_bl : fr16.block = 0 := by simp [fr16, fr15, fr14, hfr13_bl]
                                          have hfr16_st : fr16.stmt = 16 := by simp [fr16, fr15, fr14, hfr13_st]
                                          refine ⟨rfl, hfr13_sess, hfr13_borrows, fun s' => by rw [hNoFlUpd _ _ hfr16_b]; rfl, nb0, none, by rw [hfr16_b, hfr16_bl]; exact hnb0, ?_, hnb0Term, rfl⟩
                                          rw [hfr16_st, ← Array.getElem?_toList, hnb0Stmts]; rfl
                                        have hAllSteps : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr16 :: rest⟩ s4 w3 :=
                                          hS0_13.trans (hS13.trans (hS14.trans hS15))
                                        obtain ⟨hRel4, hs4Sz, hs4Ne⟩ := StRel.writeSingleWordObj hRel3 heTmp3 hcls hty hNewLt
                                        have hG_le_G3 : G ≤ G3 := W.le_trans hG_le_G1 (W.le_trans hG1_le_G2 hG2_le_G3)
                                        have hcTmpLt3 : eTmp.cell < s3.cells.size := (Array.getElem?_eq_some_iff.mp hcell3).1
                                        have hs4Self : s4.cells[eTmp.cell]? = some (some (.agg #[.int newU])) :=
                                          setCell_self hcTmpLt3
                                        refine ⟨fun envF hsF heq => ?_, fun out heq _ => by cases heq⟩
                                        cases heq
                                        refine ⟨G3, s4, w3, newU, hG_le_G3, hG3_spent,
                                          by rw [hs4Sz]; exact Nat.le_trans hk1.1 (Nat.le_trans hk2.1 hk3.1),
                                          ?_, ?_, ?_, ⟨fr0, s, w, fr16, hentSet, hAllSteps, hAtRet⟩, hNewLt, hs4Self, hRel4⟩
                                        · intro id hid hne hok0
                                          rw [hs4Ne id hne]
                                          have hok1 : id ∈ (G.forCall (eTmp.cell :: G.frozen) hs.heapReq).frozen ∨
                                              ¬ ∃ e ∈ (G.forCall (eTmp.cell :: G.frozen) hs.heapReq).objs, e.cell = id := by
                                            rcases hok0 with hfr | hno
                                            · exact .inl (List.mem_cons_of_mem _ hfr)
                                            · exact .inr hno
                                          have hok2 : id ∈ (G1.forCall (eTmp.cell :: G1.frozen) hs1.heapReq).frozen ∨
                                              ¬ ∃ e ∈ (G1.forCall (eTmp.cell :: G1.frozen) hs1.heapReq).objs, e.cell = id := by
                                            rcases hok0 with hfr | hno
                                            · exact .inl (List.mem_cons_of_mem _ (hG_le_G1.2.2.2.1 ▸ hfr))
                                            · exact .inr fun ⟨e, he, hc⟩ =>
                                                let ⟨e', he', hc'⟩ := hk1.2.2.1 e he (hc ▸ hid)
                                                hno ⟨e', he', hc'.trans hc⟩
                                          have hok3 : id ∈ (G2.forCall (eTmp.cell :: G2.frozen) hs2.heapReq).frozen ∨
                                              ¬ ∃ e ∈ (G2.forCall (eTmp.cell :: G2.frozen) hs2.heapReq).objs, e.cell = id := by
                                            rcases hok0 with hfr | hno
                                            · exact .inl (List.mem_cons_of_mem _ (hG1_le_G2.2.2.2.1 ▸ hG_le_G1.2.2.2.1 ▸ hfr))
                                            · exact .inr fun ⟨e, he, hc⟩ =>
                                                let ⟨e2, he2, hc2⟩ := hk2.2.2.1 e he (hc ▸ Nat.lt_of_lt_of_le hid hk1.1)
                                                let ⟨e1, he1, hc1⟩ := hk1.2.2.1 e2 he2 (hc2 ▸ hc ▸ hid)
                                                hno ⟨e1, he1, hc1.trans (hc2.trans hc)⟩
                                          rw [hk3.2.1 id (Nat.lt_of_lt_of_le hid (Nat.le_trans hk1.1 hk2.1)) hok3,
                                              hk2.2.1 id (Nat.lt_of_lt_of_le hid hk1.1) hok2,
                                              hk1.2.1 id hid hok1]
                                        · intro e he hlt
                                          obtain ⟨e2, he2, hc2⟩ := hk3.2.2.1 e he (Nat.lt_of_lt_of_le hlt (Nat.le_trans hk1.1 hk2.1))
                                          obtain ⟨e1, he1, hc1⟩ := hk2.2.2.1 e2 he2 (hc2 ▸ Nat.lt_of_lt_of_le hlt hk1.1)
                                          obtain ⟨e0, he0, hc0⟩ := hk1.2.2.1 e1 he1 (hc1 ▸ hc2 ▸ hlt)
                                          exact ⟨e0, he0, hc0.trans (hc1.trans hc2)⟩
                                        · intro id hid x hx
                                          by_cases hEq : id = eTmp.cell
                                          · subst hEq; exact ⟨.agg #[.int newU], hs4Self⟩
                                          · obtain ⟨x1, hx1⟩ := hk1.2.2.2 id hid x hx
                                            obtain ⟨x2, hx2⟩ := hk2.2.2.2 id (Nat.lt_of_lt_of_le hid hk1.1) x1 hx1
                                            obtain ⟨x3, hx3⟩ := hk3.2.2.2 id (Nat.lt_of_lt_of_le hid (Nat.le_trans hk1.1 hk2.1)) x2 hx2
                                            exact ⟨x3, by rw [hs4Ne id hEq]; exact hx3⟩
                                  · refine ⟨fun _ _ heq => (by cases heq), fun out' heq hq => ?_⟩
                                    cases heq
                                    have hCO3 := hM rPack gPackN _ _ _ hrPmem hrPf (hrPsym ▸ hM3)
                                      (G2.forCall (eTmp.cell :: G2.frozen) hs2.heapReq) s2 w2 #[.int valU] #[]
                                      ({ fr10 with work := [], pending := some ⟨.define vPkN, #[]⟩ } :: rest)
                                      hG3_bud hAR3 hEC3 hG3_rel
                                    have hq10 := quietB_park_simple (v := vPkN) hAt10 hfr10_borrows hfr10_sess hq
                                    obtain ⟨e, hex, hm⟩ := hCO3.2 out rfl hq10
                                    obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exits hAt10 hArgs3N hbP hex
                                    have hPre := hS0_10
                                    exact ⟨e, .inr ⟨fr0, s, w, m, sm, wm, hentSet, hPre.trans hstEx, hExit⟩, hm⟩
                            · refine ⟨fun _ _ heq => (by cases heq), fun out' heq hq => ?_⟩
                              cases heq
                              have hCO2 := hM rMask gMaskN _ _ _ hrMmem hrMf (hrMsym ▸ hM2)
                                (G1.forCall (eTmp.cell :: G1.frozen) hs1.heapReq) s1 w1 #[.int bits] #[]
                                ({ fr4 with work := [], pending := some ⟨.define vFmN, #[]⟩ } :: rest)
                                hG2_bud hAR2 hEC2 hG2_rel
                              have hq4 := quietB_park_simple (v := vFmN) hAt4 hfr4_borrows hfr4_sess hq
                              obtain ⟨e, hex, hm⟩ := hCO2.2 out rfl hq4
                              obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exits hAt4 hArgs2N hbM hex
                              exact ⟨e, .inr ⟨fr0, s, w, m, sm, wm, hentSet, hS0_4.trans hstEx, hExit⟩, hm⟩
                      · refine ⟨fun _ _ heq => (by cases heq), fun out' heq hq => ?_⟩
                        cases heq
                        have hCO1 := hM rShift gShiftN _ _ _ hrSmem hrSf (hrSsym ▸ hM1)
                          (G.forCall (eTmp.cell :: G.frozen) hs.heapReq) s w #[.int offU, .int bits] #[]
                          ({ fr1 with work := [], pending := some ⟨.define vSh0, #[]⟩ } :: rest)
                          hG1_bud hAR1 hEC1 hG1_rel
                        have hq1 := quietB_park_simple (v := vSh0) hAt1 rfl rfl hq
                        obtain ⟨e, hex, hm⟩ := hCO1.2 out rfl hq1
                        obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exits hAt1 hArgs1N hbS hex
                        exact ⟨e, .inr ⟨fr0, s, w, m, sm, wm, hentSet, hS0.trans hstEx, hExit⟩, hm⟩
                    have hEnv0 : ∀ x, Fe.Sonatina.H.enter S.module.structs env0 prevU b1 = some x → x = env0 := by
                      intro x hx
                      cases prevU <;> simp [Fe.Sonatina.H.enter, hb1Phis, bindVals] at hx <;> exact hx.symm
                    cases hr' with
                    | goto hb' he' hbodyM ht' _ =>
                      rw [hbU0_find] at hb'; cases hb'
                      rw [hb1Term] at ht'; simp [stepTerm] at ht'
                    | halt hb' he' hbodyM ht' =>
                      rw [hbU0_find] at hb'; cases hb'
                      rw [hb1Term] at ht'; simp [stepTerm] at ht'
                    | ret hb' he' hbodyM ht' =>
                      rw [hbU0_find] at hb'; cases hb'
                      have hx := hEnv0 _ he'; subst hx
                      rw [hb1Term] at ht'; simp [stepTerm] at ht'; subst ht'
                      refine ⟨fun vals hs' heq => ?_, fun _ heq _ => by cases heq⟩
                      cases heq
                      obtain ⟨G', s', w', newVal, hGle, hGsp, hSz, hKeep, hNoNew, hAlive, hRet, hNewLt, hCell', hRel'⟩ :=
                        (hbodyMain hbodyM).1 _ _ rfl
                      exact ⟨G', s', w', newVal, hGle, hGsp, hSz, hKeep, hNoNew, hAlive, hRet, rfl, hNewLt, hCell', hRel'⟩
                    | bodyHalt hb' he' hbodyM =>
                      rw [hbU0_find] at hb'; cases hb'
                      have hx := hEnv0 _ he'; subst hx
                      refine ⟨fun _ _ heq => (by cases heq), fun out' heq hq => ?_⟩
                      cases heq
                      exact (hbodyMain hbodyM).2 _ rfl hq

/-! ### Section 5: `SolSlot::write<T>` Soundness -/

/-- Soundness of `SolSlot::write<T>` for narrow unsigned packed scalars (`0 < bits < 256`, `bits ≠ 1`). -/
theorem solSlotWrite_sound {B : Budgets} {P : Program} {S : HSection} {fns : List FnRec} {r : FnRec} {fid : FuncId}
    {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {M : String → List Fe.Sonatina.H.Val → Fe.Sonatina.H.State → FOut → Prop}
    {vs : List Fe.Sonatina.H.Val} {hs : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s : InterpState} {w : World} {args : Array Value} {effects : Array (Nat × Ref)} {rest : List Frame}
    (hok : solSlotWriteRecOk B P S.module fns r = true)
    (hfid : r.func? = some fid)
    (hM : ∀ r' fid' vs' hs' o', r' ∈ fns → r'.func? = some fid' → M r'.symbol vs' hs' o' →
      CalleeOk B P regionLen creations I r' fid' vs' hs' o')
    (hbud : budgetOf B r.symbol > 0 → G.req0 + G.spent + budgetOf B r.symbol < heapBudget)
    (ha : ArgsRelB G s r args effects vs)
    (hrel : StRel G s w hs)
    (hrun : ExecFuncM S I M r.symbol vs hs o) :
    (∀ vals hs', o = .ret vals hs' → ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
      CellsKeep s.cells.size s s' G G' ∧
      ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
      ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → QuietB rest → ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧
      OutMatches out e) := by
  unfold solSlotWriteRecOk at hok
  split at hok; swap; · cases hok
  rename_i fid' psOrig bits horig hparams hret
  have hfidEq : fid' = fid := by simp [FnRec.func?, horig] at hfid; exact hfid
  subst fid'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hpsLen3, hbitsPos⟩, hbitsNe1⟩, hbitsLt256⟩, hwidths⟩, hrest⟩ := hok
  cases huf : S.module.func? r.symbol with
  | none => simp [huf] at hrest
  | some fU =>
    cases hbodyN : Fe.Link2.Events.bodyOf P fid with
    | none => simp [huf, hbodyN] at hrest
    | some b =>
      rw [huf, hbodyN] at hrest; dsimp only at hrest
      split at hrest; swap; · cases hrest
      rename_i vSlot vOff vVal bits' b0 hfUParams hfUHead
      simp only [Bool.and_eq_true, beq_iff_eq] at hrest
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbits', hbEnt⟩, hbPC⟩, hbBlks⟩, hbRootsSz⟩, hbNoFl⟩, hbInp3⟩, hv0Walk⟩, hr0Info⟩, hb0Match⟩ := hrest
      subst bits'
      cases hv0_ : b.values[0]? with
      | none => simp [hv0_] at hv0Walk
      | some vInfo0 =>
        rw [hv0_] at hv0Walk; dsimp only at hv0Walk
        cases ht0_ : P.types[vInfo0.ty]? with
        | none => simp [ht0_] at hv0Walk
        | some tInfo0 =>
          rw [ht0_] at hv0Walk
          cases hk0_ : tInfo0.kind <;> simp [hk0_] at hv0Walk
          rename_i ck0 solSlotTy
          obtain ⟨hpinSolB, hv0Walk⟩ := hv0Walk
          have hpinSol : pinnedSpace P solSlotTy .storage = .storage := by
            cases hps : pinnedSpace P solSlotTy .storage <;> simp [hps] at hpinSolB
            rfl
          cases hwalk : walkState0? P .storage solSlotTy [.field 0, .field 0] with
          | none => simp [hwalk] at hv0Walk
          | some spLeaf =>
            rcases spLeaf with ⟨sp', leaf⟩
            cases sp' <;> simp [hwalk] at hv0Walk
            cases hr0_ : b.roots[0]? with
            | none => simp [hr0_] at hr0Info
            | some ri0 =>
              rw [hr0_] at hr0Info
              cases hrk0 : ri0.kind <;> simp [hrk0] at hr0Info
              rename_i rnm0
              obtain ⟨sInfoW, f0W, hwsW, hwkW, _⟩ := isSingleU256StructN_spec hr0Info
              split at hb0Match; swap; · cases hb0Match
              rename_i vObj wTy wTy' bid1 hb0Body hb0Term
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb0Match
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨hSingleStruct, hwTy'⟩, hvSlotOff⟩, hvSlotVal⟩, hvOffVal⟩, hvObjSlot⟩, hvObjOff⟩, hvObjVal⟩, hb1Lookup⟩ := hb0Match
              subst hwTy'
              obtain ⟨wName, rfl, hwLookup⟩ := isSingleI256Struct_spec hSingleStruct
              obtain ⟨hwhT, hwSz, hwGep, hwFits⟩ := singleStruct_props hwLookup
              cases hb1_ : fU.block? bid1 with
              | none => simp [hb1_] at hb1Lookup
              | some b1 =>
                rw [hb1_] at hb1Lookup
                simp only [Bool.and_eq_true] at hb1Lookup
                obtain ⟨hb1Phis, hb1Match⟩ := hb1Lookup
                split at hb1Match; swap; · cases hb1Match
                rename_i bidFull bidPart hb1Body hb1Term
                cases hbPart_ : fU.block? bidPart with
                | none => simp [hbPart_] at hb1Match
                | some bPart =>
                  rw [hbPart_] at hb1Match
                  simp only [Bool.and_eq_true] at hb1Match
                  obtain ⟨hbPartPhis, hbPartMatch⟩ := hb1Match
                  split at hbPartMatch; swap; · cases hbPartMatch
                  rename_i vOld aSlot0 vAgg wTy1 wTy2 aOld wTy3 aObj0 aAgg setU aObj1 aOff aVal
                    vP0 wTy4 aObj2 vNew aP0 aSlot1 aNew bidEnd hbPartBody hbPartTerm
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbPartMatch
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
                    haSlot0, hwTy1⟩, hwTy2⟩, hwTy3⟩, hwTy4⟩, haOld⟩, haObj0⟩, haAgg⟩, haObj1⟩, haOff⟩, haVal⟩,
                    haObj2⟩, haP0⟩, haSlot1⟩, haNew⟩,
                    hvSlotOld⟩, hvSlotAgg⟩, hvSlotP0⟩, hvSlotNew⟩,
                    hvOffOld⟩, hvOffAgg⟩, hvValOld⟩, hvValAgg⟩, hvObjOld⟩, hvObjAgg⟩, hvOldAgg⟩,
                    hReachEnd⟩, hNBlocks⟩ := hbPartMatch
                  subst aSlot0 wTy1 wTy2 wTy3 wTy4 aOld aObj0 aAgg aObj1 aOff aVal
                    aObj2 aP0 aSlot1 aNew
                  cases hnb0 : b.blocks[0]? with
                  | none => simp [hnb0] at hNBlocks
                  | some nb0 =>
                    cases hnb2 : b.blocks[2]? with
                    | none => simp [hnb0, hnb2] at hNBlocks
                    | some nb2 =>
                      cases hnb3 : b.blocks[3]? with
                      | none => simp [hnb0, hnb2, hnb3] at hNBlocks
                      | some nb3 =>
                        rw [hnb0, hnb2, hnb3] at hNBlocks
                        simp only [Bool.and_eq_true] at hNBlocks
                        obtain ⟨⟨⟨⟨⟨⟨hnb0P, hnb2P⟩, hnb3P⟩, hnb3St⟩, hnb3TermB⟩, hnb0Ok⟩, hnb2Ok⟩ := hNBlocks
                        have hnb3Term : nb3.terminator = .return none := by
                          cases ht : nb3.terminator <;> simp [ht] at hnb3TermB
                          rename_i ro; cases ro <;> simp at hnb3TermB; rfl
                        split at hnb0Ok; swap; · cases hnb0Ok
                        rename_i s0_0 vB cb s0_1 v256 c256 s0_2 vEq opB op256 cnd eF eT hnb0Stmts hnb0Term
                        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hnb0Ok
                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hc256⟩, hopB⟩, hop256⟩, hcnd⟩, heTBlk⟩, heTArgs⟩,
                          hvBLt⟩, hv256Lt⟩, hvEqLt⟩, hvB0⟩, hvB1⟩, hvB2⟩, hv256_0⟩, hv256_1⟩, hv256_2⟩, hv256_B⟩,
                          hvEq0⟩, hvEq1⟩, hvEq2⟩, hvBU256⟩ := hnb0Ok
                        obtain ⟨hnb2TermB, hnb2Ok⟩ := hnb2Ok
                        have hnb2Term : nb2.terminator = .goto ⟨3, #[]⟩ := by
                          cases ht : nb2.terminator <;> simp [ht] at hnb2TermB
                          rename_i tgt; rcases tgt with ⟨tb, ta⟩; cases tb with
                          | zero => simp at hnb2TermB
                          | succ n => cases n with
                            | zero => simp at hnb2TermB
                            | succ n => cases n with
                              | zero => simp at hnb2TermB
                              | succ n => cases n with
                                | succ _ => simp at hnb2TermB
                                | zero => simp [Array.isEmpty_iff] at hnb2TermB; subst hnb2TermB; rfl
                        split at hnb2Ok; swap; · cases hnb2Ok
                        rename_i st0 st1 st2 st3 st4 st5 st6 st7 st8 st9 st10 hnb2Stmts
                        rcases st0 with ⟨s2_0, k0⟩; rcases st1 with ⟨s2_1, k1⟩; rcases st2 with ⟨s2_2, k2⟩; rcases st3 with ⟨s2_3, k3⟩
                        rcases st4 with ⟨s2_4, k4⟩; rcases st5 with ⟨s2_5, k5⟩; rcases st6 with ⟨s2_6, k6⟩; rcases st7 with ⟨s2_7, k7⟩
                        rcases st8 with ⟨s2_8, k8⟩; rcases st9 with ⟨s2_9, k9⟩; rcases st10 with ⟨s2_10, k10⟩
                        dsimp only at hnb2Ok
                        split at hnb2Ok; swap; · cases hnb2Ok
                        rename_i vOldN plLd mdLd vAggN aggTy fsAgg vFwdN opFwd plR0 opStore0
                        split at hnb2Ok; swap; · cases hnb2Ok
                        rename_i vBrw plB vCallRes csSet setN aSet eSet acc vLd2 plR0f mdLd2
                        split at hnb2Ok; swap; · cases hnb2Ok
                        rename_i plSt svLd2 vU0 vU1 opU
                        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hnb2Ok
                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
                          hplLdB, hplLdP⟩, hplLdTy⟩, hfsAgg⟩, hopFwd⟩, hplR0B⟩, hplR0P⟩, hopStore0⟩,
                          hplBB⟩, hplBP⟩, haSet⟩, hacc⟩, hplR0fB⟩, hplR0fP⟩, hplR0fTy⟩,
                          hplStB⟩, hplStP⟩, hplStTy⟩, hsvLd2⟩, hopU⟩,
                          hvOldNLt⟩, hvAggNLt⟩, hvFwdNLt⟩, hvBrwLt⟩, hvCallResLt⟩, hvLd2Lt⟩, hvU0Lt⟩, hvU1Lt⟩,
                          hvOld0⟩, hvOld1⟩, hvOld2⟩, hvAgg0⟩, hvAgg1⟩, hvAgg2⟩, hvFwd0⟩, hvFwd1⟩, hvFwd2⟩,
                          hvBrw0⟩, hvBrw1⟩, hvBrw2⟩, hvCR0⟩, hvLd2_0⟩, hvU0_0⟩, hvU1_0⟩, hWordSetOk⟩ := hnb2Ok
                        have hfsAgg1 : ∃ op0, fsAgg = #[op0] ∧ op0.value = vOldN := by
                          rcases fsAgg with ⟨l⟩; cases l with
                          | nil => simp at hfsAgg
                          | cons op0 t => cases t with
                            | cons _ _ => simp at hfsAgg
                            | nil => exact ⟨op0, rfl, by simpa using hfsAgg⟩
                        have hEset : eSet = #[] := by unfold callArgsIs at haSet; simp only [Bool.and_eq_true, Array.isEmpty_iff] at haSet; exact haSet.1
                        subst hEset
                        have hAset3 : ∃ o0 o1 o2, aSet = #[o0, o1, o2] ∧ o0.value = vBrw ∧ o1.value = 1 ∧ o2.value = 2 := by
                          unfold callArgsIs at haSet
                          rcases aSet with ⟨l⟩; cases l with
                          | nil => simp at haSet
                          | cons o0 t => cases t with
                            | nil => simp at haSet
                            | cons o1 t2 => cases t2 with
                              | nil => simp at haSet
                              | cons o2 t3 => cases t3 with
                                | cons _ _ => simp at haSet
                                | nil =>
                                  simp only [Array.isEmpty_empty, Bool.true_and, List.map_cons, List.map_nil,
                                    beq_iff_eq, List.cons.injEq, and_true] at haSet
                                  exact ⟨o0, o1, o2, rfl, haSet.1, haSet.2.1, haSet.2.2⟩
                        obtain ⟨opAgg0, rfl, hopAgg0⟩ := hfsAgg1
                        obtain ⟨oSet0, oSet1, oSet2, rfl, hoSet0, hoSet1, hoSet2⟩ := hAset3
                        -- Unpack ArgsRelB
                        obtain ⟨hArity, hvsLen, hInRel, _⟩ := ha
                        have har3 : args.size = 3 := by simpa [FnRec.arity, horig, hpsLen3] using hArity
                        rw [hparams] at hvsLen hInRel
                        cases vs with
                        | nil => simp at hvsLen
                        | cons vs0 vs' => cases vs' with
                          | nil => simp at hvsLen
                          | cons vs1 vs'' => cases vs'' with
                            | nil => simp at hvsLen
                            | cons vs2 vs''' => cases vs''' with
                              | cons _ _ => simp at hvsLen
                              | nil =>
                                have hI0 := hInRel 0 _ _ rfl rfl
                                have hI1 := hInRel 1 _ _ rfl rfl
                                have hI2 := hInRel 2 _ _ rfl rfl
                                obtain ⟨a0, ha0, hv0Rel⟩ := hI0
                                obtain ⟨a1, ha1, hv1Rel⟩ := hI1
                                obtain ⟨a2, ha2, hv2Rel⟩ := hI2
                                cases a0 with
                                | ref rf0 =>
                                  cases rf0 with
                                  | host sp0 slotU lane0 =>
                                    cases vs0 with
                                    | int b0_ slotU' =>
                                      obtain ⟨rfl, rfl, rfl, hslotEq⟩ := hv0Rel
                                      subst slotU'
                                      obtain ⟨offU, hoffLt, rfl, hvs1Eq⟩ := valRel_u256_unpack hv1Rel
                                      cases hvs1Eq
                                      have hvalUnpack : ∃ valU : Nat, valU < 2 ^ bits ∧ a2 = .int valU ∧ vs2 = .int bits valU := by
                                        cases a2 with
                                        | int n => cases vs2 with
                                          | int bw xv =>
                                            obtain ⟨hbw, rfl, _, hfits⟩ := hv2Rel; subst bw
                                            have hnb : 0 ≤ n ∧ n < ((2 ^ bits : Nat) : Int) := by
                                              simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hfits
                                              exact ⟨hfits.1, by simpa [Int.natCast_pow] using hfits.2⟩
                                            have hpat : (Sem.IntTy.mk bits false).pattern n = n.toNat := by
                                              simp only [Sem.IntTy.pattern, Int.emod_eq_of_lt hnb.1 hnb.2]
                                            exact ⟨n.toNat, by omega, by congr 1; omega, by rw [hpat]⟩
                                          | _ => simp [ValRel] at hv2Rel
                                        | bool _ => cases vs2 with
                                          | int _ _ => exact absurd hv2Rel.1 hbitsNe1
                                          | _ => simp [ValRel] at hv2Rel
                                        | _ => simp [ValRel] at hv2Rel
                                      obtain ⟨valU, hvalLt, rfl, rfl⟩ := hvalUnpack
                                      have hargsEq : args = #[.ref (.host .storage slotU none), .int offU, .int valU] := by
                                        rcases args with ⟨l⟩
                                        cases l with
                                        | nil => simp at har3
                                        | cons x0 t0 => cases t0 with
                                          | nil => simp at har3
                                          | cons x1 t1 => cases t1 with
                                            | nil => simp at har3
                                            | cons x2 t2 => cases t2 with
                                              | cons _ _ => simp at har3
                                              | nil =>
                                                simp at ha0 ha1 ha2; subst ha0 ha1 ha2; rfl
                                      subst hargsEq
                                      -- Invert ExecFuncM for SolSlot::write
                                      cases hrun with
                                      | mk hf' he' hp' hr0 =>
                                        rw [huf] at hf'; cases hf'
                                        rw [hfUHead] at he'; cases he'
                                        rw [hfUParams] at hp'
                                        have hSlotLt : slotU < 2 ^ 256 := by
                                          simp only [bindVals] at hp'
                                          split at hp'; swap; · cases hp'
                                          rename_i hfc
                                          simp only [List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
                                            Fe.Sonatina.H.Val.fitsIn, Bool.and_eq_true, decide_eq_true_eq] at hfc
                                          exact hfc.2.1.2
                                        have hfitsW0 : (Fe.Sonatina.H.Val.int 256 slotU).fitsIn S.module.structs (.int 256) = true := by
                                          simpa [Fe.Sonatina.H.Val.fitsIn] using hSlotLt
                                        have hfitsW1 : (Fe.Sonatina.H.Val.int 256 offU).fitsIn S.module.structs (.int 256) = true := by
                                          simpa [Fe.Sonatina.H.Val.fitsIn] using hoffLt
                                        have hfitsW2 : (Fe.Sonatina.H.Val.int bits valU).fitsIn S.module.structs (.int bits) = true := by
                                          simpa [Fe.Sonatina.H.Val.fitsIn] using hvalLt
                                        simp only [bindVals, List.length_cons, List.length_nil, beq_self_eq_true,
                                          List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
                                          hfitsW0, hfitsW1, hfitsW2, Bool.and_self, ↓reduceIte, List.foldl_cons, List.foldl_nil,
                                          Option.some.injEq] at hp'
                                        subst hp'
                                        have hb0_find : fU.block? b0.id = some b0 := by
                                          cases hblks : fU.blocks with
                                          | nil => simp [hblks] at hfUHead
                                          | cons bh bt =>
                                            rw [hblks] at hfUHead; simp at hfUHead; subst hfUHead
                                            simp [Fe.Sonatina.H.HFunc.block?, hblks]
                                        set envW0 : HEnv := ((({} : HEnv).insert vSlot (.int 256 slotU)).insert vOff (.int 256 offU)).insert vVal (.int bits valU)
                                        -- Invert ExecBlocksM on b0: objAlloc wTy + jump bid1
                                        have hEnvW0 : ∀ x, Fe.Sonatina.H.enter S.module.structs envW0 none b0 = some x → x = envW0 := by
                                          intro x hx
                                          cases hph : b0.phis with
                                          | nil => simp [Fe.Sonatina.H.enter, hph, bindVals] at hx; exact hx.symm
                                          | cons _ _ => simp [Fe.Sonatina.H.enter, hph] at hx
                                        have hInvertB0 : ∀ {bo : BOut} (hbm0 : ExecBodyM S I M envW0 b0.body hs bo),
                                            ∃ addr fresh, fresh.length = 32 ∧
                                              bo = .cont (envW0.insert vObj (.ptr hs.blocks.size 0)) (hs.allocObj 32 addr fresh) := by
                                          intro bo hbm0
                                          rw [hb0Body] at hbm0
                                          cases hbm0 with
                                          | step hi _ _ => simp [stepInst] at hi
                                          | exit hi => simp [stepInst] at hi
                                          | ub hi => simp [stepInst] at hi
                                          | alloca hsi _ _ _ _ _ => cases hsi
                                          | malloc hsi _ _ _ _ _ _ _ => cases hsi
                                          | exhausted hsi _ _ _ => cases hsi
                                          | call hsi _ _ _ _ _ => cases hsi
                                          | callHalt hsi _ _ _ => cases hsi
                                          | objAlloc hsi hn ha' hf' hbv' hr' =>
                                            cases hsi
                                            rw [hwSz] at hn; cases hn
                                            have hfitsObj : (Fe.Sonatina.H.Val.ptr hs.blocks.size 0).fitsIn S.module.structs (.objRef (.struct wName)) = true := by
                                              simp [Fe.Sonatina.H.Val.fitsIn]
                                            simp only [bindVals, List.length_cons, List.length_nil, beq_self_eq_true,
                                               List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
                                               hfitsObj, Bool.and_self, ↓reduceIte, List.foldl_cons, List.foldl_nil,
                                               Option.some.injEq] at hbv'; subst hbv'
                                            cases hr'
                                            exact ⟨_, _, hf', rfl⟩
                                        cases hr0 with
                                        | bodyHalt hb' he' hbm0 =>
                                          rw [hb0_find] at hb'; cases hb'
                                          have hx := hEnvW0 _ he'; subst hx
                                          obtain ⟨_, _, _, hcon⟩ := hInvertB0 hbm0; cases hcon
                                        | ret hb' he' hbm0 ht' =>
                                          rw [hb0_find] at hb'; cases hb'
                                          rw [hb0Term] at ht'; simp [stepTerm] at ht'
                                        | halt hb' he' hbm0 ht' =>
                                          rw [hb0_find] at hb'; cases hb'
                                          rw [hb0Term] at ht'; simp [stepTerm] at ht'
                                        | goto hb' he' hbm0 ht' hr1 =>
                                          rw [hb0_find] at hb'; cases hb'
                                          have hx := hEnvW0 _ he'; subst hx
                                          obtain ⟨addrObj, freshObj, hfresh32, hok0⟩ := hInvertB0 hbm0
                                          cases hok0
                                          rw [hb0Term] at ht'; simp [stepTerm] at ht'; subst ht'
                                          set envW1 := envW0.insert vObj (.ptr hs.blocks.size 0)
                                          set hs1 := hs.allocObj 32 addrObj freshObj
                                          -- Invert ExecBlocksM on b1: [] + br 0 bidFull bidPart
                                          have hEnvW1 : ∀ x, Fe.Sonatina.H.enter S.module.structs envW1 (some b0.id) b1 = some x → x = envW1 := by
                                            intro x hx
                                            cases hph : b1.phis with
                                            | nil => simp [Fe.Sonatina.H.enter, hph, bindVals] at hx; exact hx.symm
                                            | cons _ _ => simp [hph] at hb1Phis
                                          cases hr1 with
                                          | bodyHalt hb' he' hbm1 =>
                                            rw [hb1_] at hb'; cases hb'; rw [hb1Body] at hbm1; cases hbm1
                                          | ret hb' he' hbm1 ht' =>
                                            rw [hb1_] at hb'; cases hb'; rw [hb1Body] at hbm1; cases hbm1
                                            rw [hb1Term] at ht'
                                            simp [stepTerm, evalOp, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.word] at ht'
                                          | halt hb' he' hbm1 ht' =>
                                            rw [hb1_] at hb'; cases hb'; rw [hb1Body] at hbm1; cases hbm1
                                            rw [hb1Term] at ht'
                                            simp [stepTerm, evalOp, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.word] at ht'
                                          | goto hb' he' hbm1 ht' hrPart =>
                                            rw [hb1_] at hb'; cases hb'
                                            have hx1 := hEnvW1 _ he'; subst hx1
                                            rw [hb1Body] at hbm1; cases hbm1
                                            rw [hb1Term] at ht'
                                            simp [stepTerm, evalOp, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.word] at ht'
                                            subst ht'
                                            -- Now enter SolSlot::write on N + allocate single-word object in G1
                                            have hsz3 : 3 ≤ b.values.size := inputsAre3_values_size hbInp3
                                            set eTmp : ObjEntry := ⟨s.cells.size, hs.blocks.size, singleWordCls, singleWordTy⟩
                                            set G1 : W := { G with objs := eTmp :: G.objs }
                                            set s1 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push ri0.ty }
                                            obtain ⟨hRel1, hG_le_G1, hk_s_s1⟩ := StRel.allocSingleWordObj (addr := addrObj) (newTy := ri0.ty) hrel hfresh32
                                            have heTmp1 : eTmp ∈ G1.objs := List.mem_cons_self ..
                                            set frW0 : Frame := { func := fid, body := b, block := 0, stmt := 0, env := (((Array.replicate b.values.size none).setIfInBounds 0 (some (.ref (.host .storage slotU none)))).setIfInBounds 1 (some (.int offU))).setIfInBounds 2 (some (.int valU)), roots := #[some (.cell s.cells.size [])], borrows := #[], pending := none, sessions := #[], flags := #[], work := [] }
                                            have hentW : EnterOk P (specHost regionLen creations) I fid
                                                #[.ref (.host .storage slotU none), .int offU, .int valU] effects s w frW0 s1 w :=
                                              enter_inputsAre3_root1 hbodyN hbEnt hbPC hbInp3 ⟨vInfo0, hv0_, by simp [ht0_]⟩ hsz3 hbNoFl hbRootsSz hr0_ hrk0
                                            have hNoFlUpd : ∀ (fr : Frame) (ev : DropPoint), fr.body = b → (fr.applyFlags ev : InterpM Env World Frame) = pure fr :=
                                              fun fr ev hfb => by rw [← hfb] at hbNoFl; exact applyFlags_eq (simpleNoFlags_noFlags hbNoFl) ev
                                            have hnb0_stmt : ∀ (k : Nat) st, nb0.statements.toList[k]? = some st → nb0.statements[k]? = some st := by
                                              intro k st hk; rw [← Array.getElem?_toList]; exact hk
                                            have hnb2_stmt : ∀ (k : Nat) st, nb2.statements.toList[k]? = some st → nb2.statements[k]? = some st := by
                                              intro k st hk; rw [← Array.getElem?_toList]; exact hk
                                            -- Step N block 0: bits == 256 -> false -> branch to block 2
                                            have hAtW0 : AtStmt frW0 nb0 ⟨s0_0, .define vB (.const cb)⟩ :=
                                              ⟨simpleNoFlags_noFlags hbNoFl, hnb0, hnb0_stmt 0 _ (by rw [hnb0Stmts]; rfl), rfl⟩
                                            have hSW0 := step_define_constU256 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                              (s := s1) (w := w) hAtW0 hcb (by simp [frW0]; omega)
                                            set frW1 := (frW0.setVal vB (.int bits)).succ
                                            have hAtW1 : AtStmt frW1 nb0 ⟨s0_1, .define v256 (.const c256)⟩ :=
                                              ⟨simpleNoFlags_noFlags hbNoFl, hnb0, hnb0_stmt 1 _ (by rw [hnb0Stmts]; rfl), rfl⟩
                                            have hSW1 := step_define_constU256 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                              (s := s1) (w := w) hAtW1 hc256 (by simp [frW1, frW0]; omega)
                                            set frW2 := (frW1.setVal v256 (.int 256)).succ
                                            have hAtW2 : AtStmt frW2 nb0 ⟨s0_2, .define vEq (.binary (.comp .eq) opB op256)⟩ :=
                                              ⟨simpleNoFlags_noFlags hbNoFl, hnb0, hnb0_stmt 2 _ (by rw [hnb0Stmts]; rfl), rfl⟩
                                            have hfrW2_B : frW2.env[opB.value]? = some (some (.int bits)) := by
                                              rw [hopB]; dsimp only [frW2]; rw [Frame.succ_env, setVal_env_ne hv256_B.symm]
                                              simpa [frW1] using setVal_env_self (fr := frW0) (v := vB) (x := .int bits) (by simp [frW0]; omega)
                                            have hfrW2_256 : frW2.env[op256.value]? = some (some (.int 256)) := by
                                              rw [hop256]; simpa [frW2] using setVal_env_self (fr := frW1) (v := v256) (x := .int 256) (by simp [frW1, frW0]; omega)
                                            have hSW2 := step_define_eqFalse (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                              (s := s1) (w := w) hAtW2 (by rw [hopB]; exact hvBU256) hfrW2_B hfrW2_256 (Nat.ne_of_lt hbitsLt256) (by simp [frW2, frW1, frW0]; exact hvEqLt)
                                            set frW3 := (frW2.setVal vEq (.bool false)).succ
                                            -- Branch to block 2
                                            set frB2_0 : Frame := frW3.goto 2
                                            have hSW_br : StepTo P (specHost regionLen creations) I ⟨frW3 :: rest⟩ s1 w ⟨frB2_0 :: rest⟩ s1 w := by
                                              have hfrW3_cnd : frW3.env[cnd.value]? = some (some (.bool false)) := by
                                                rw [hcnd]; simpa [frW3] using setVal_env_self (fr := frW2) (v := vEq) (x := .bool false) (by simp [frW2, frW1, frW0]; omega)
                                              have hstNone : nb0.statements[frW3.stmt]? = none := by
                                                rw [← Array.getElem?_toList, hnb0Stmts]; rfl
                                              have hnb2P' : nb2.params.toList = [] := by
                                                cases hp : nb2.params.toList with | nil => rfl | cons _ _ => simp [Array.isEmpty, ← Array.length_toList, hp] at hnb2P
                                              have hnb2Psz : nb2.params.size = 0 := by simp [← Array.length_toList, hnb2P']
                                              have heTAsz : eT.args.size = 0 := by simp [Array.isEmpty_iff] at heTArgs; simp [heTArgs]
                                              have hbr := stepTo_branch (P := P) (host := specHost regionLen creations) (I := I)
                                                (fr := frW3) (blk := nb0) (blkT := nb2) (bb := false) (vs := []) (rest := rest) (s := s1) (w := w)
                                                ⟨simpleNoFlags_noFlags hbNoFl, hnb0, hstNone, rfl⟩ hnb0Term hfrW3_cnd
                                                (by simp [frW3, frW2, frW1, frW0, heTBlk, hnb2]) (by simp [hnb2Psz, heTAsz])
                                                (by intro v hv; rw [← Array.mem_toList_iff, hnb2P'] at hv; cases hv)
                                                (by simp [heTAsz]) (by intro _ _ _ _ h; cases h)
                                              simpa [Frame.jumpArgs, Frame.goto, heTBlk, hnb2P', frB2_0] using hbr
                                            have hfrB2_0_0 : frB2_0.env[0]? = some (some (.ref (.host .storage slotU none))) := by
                                              simp only [frB2_0, Frame.goto, frW3, frW2, frW1, succ_setVal_env_ne _ hvEq0.symm,
                                                succ_setVal_env_ne _ hv256_0.symm, succ_setVal_env_ne _ hvB0.symm]
                                              simp [frW0, show 0 < b.values.size by omega]
                                            have hfrB2_0_1 : frB2_0.env[1]? = some (some (.int offU)) := by
                                              simp only [frB2_0, Frame.goto, frW3, frW2, frW1, succ_setVal_env_ne _ hvEq1.symm,
                                                succ_setVal_env_ne _ hv256_1.symm, succ_setVal_env_ne _ hvB1.symm]
                                              simp [frW0, show 1 < b.values.size by omega]
                                            have hfrB2_0_2 : frB2_0.env[2]? = some (some (.int valU)) := by
                                              simp only [frB2_0, Frame.goto, frW3, frW2, frW1, succ_setVal_env_ne _ hvEq2.symm,
                                                succ_setVal_env_ne _ hv256_2.symm, succ_setVal_env_ne _ hvB2.symm]
                                              simp [frW0, show 2 < b.values.size by omega]
                                            have hSW_toB2 : Steps P (specHost regionLen creations) I ⟨frW0 :: rest⟩ s1 w ⟨frB2_0 :: rest⟩ s1 w :=
                                              hSW0.trans (hSW1.trans (hSW2.trans (.single hSW_br)))
                                            have hfrB2_0_b : frB2_0.body = b := rfl
                                            have hfrB2_0_bl : frB2_0.block = 2 := rfl
                                            have hfrB2_0_st : frB2_0.stmt = 0 := rfl
                                            have hfrB2_0_w : frB2_0.work = [] := rfl
                                            have hfrB2_0_sz : frB2_0.env.size = b.values.size := by simp [frB2_0, Frame.goto, frW3, frW2, frW1, frW0]
                                            have hfrB2_0_r0 : frB2_0.roots[0]? = some (some (.cell eTmp.cell [])) := by
                                              change frW3.roots[0]? = some (some (.cell eTmp.cell []))
                                              exact setVal_succ_roots0 hr0_ hrk0 (setVal_succ_roots0 hr0_ hrk0 (setVal_succ_roots0 hr0_ hrk0 (rfl : frW0.roots[0]? = some (some (.cell eTmp.cell [])))))
                                            have hfrB2_0_pend : frB2_0.pending = none := rfl
                                            have hfrB2_0_borrows : frB2_0.borrows = #[] := rfl
                                            have hfrB2_0_sess : frB2_0.sessions = #[] := rfl
                                            clear_value frB2_0
                                            -- Single-pass body proof on bPart.body for ANY bo : BOut
                                            have hEnvPart : ∀ x, Fe.Sonatina.H.enter S.module.structs envW1 (some bid1) bPart = some x → x = envW1 := by
                                              intro x hx
                                              cases hph : bPart.phis with
                                              | nil => simp [Fe.Sonatina.H.enter, hph, bindVals] at hx; exact hx.symm
                                              | cons _ _ => simp [hph] at hbPartPhis
                                            have hPartMain : ∀ {bo : BOut} (hbmP : ExecBodyM S I M envW1 bPart.body hs1 bo),
                                                (∀ envF hsF, bo = .cont envF hsF →
                                                  ∃ G' s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
                                                    CellsKeep s.cells.size s s' G G' ∧
                                                    ReturnsTo P (specHost regionLen creations) I fid
                                                      #[.ref (.host .storage slotU none), .int offU, .int valU] effects rest s w .unit s' w' ∧
                                                    StRel G' s' w' hsF) ∧
                                                (∀ out, bo = .halt out → QuietB rest →
                                                  ∃ e, ExitsWith P (specHost regionLen creations) I fid
                                                    #[.ref (.host .storage slotU none), .int offU, .int valU] effects rest s w e ∧
                                                    OutMatches out e) := by
                                              intro bo hbmP
                                              rw [hbPartBody] at hbmP
                                              -- U Inst 0: vOld = evm.sload vSlot
                                              set oldU := (slotWord I hs1.world.accounts (UInt256.ofNat slotU)).toNat
                                              have holdEqW : oldU = (slotWord I w.accounts (UInt256.ofNat slotU)).toNat := by
                                                simp [oldU, hs1, hRel1.world.1]
                                              have holdLt : oldU < 2 ^ 256 := (slotWord I hs1.world.accounts (UInt256.ofNat slotU)).val.isLt
                                              have hEvSlot : evalOp envW1 (.var vSlot) = some (.int 256 slotU) := by
                                                simp only [evalOp, envW1, envW0, env_get_insert_ne hvObjSlot, env_get_insert_ne hvSlotVal.symm, env_get_insert_ne hvSlotOff.symm, Std.TreeMap.getElem?_insert_self]
                                              have hStepP0 : stepInst S.ctx I envW1 hs1
                                                  (.base (.evm .sload [.var vSlot])) = .ok [.int 256 oldU] hs1 := by
                                                simpa [oldU] using stepInst_sload (c := S.ctx) (I := I) (st := hs1) hEvSlot
                                              obtain ⟨envP1, hbvP1, hbmP1⟩ := execBodyM_step_ok hStepP0 ⟨by simp, by simp, by simp, by simp⟩ hbmP
                                              have hfitsOld : (Fe.Sonatina.H.Val.int 256 oldU).fitsIn S.module.structs (.int 256) = true := by
                                                simpa [Fe.Sonatina.H.Val.fitsIn] using holdLt
                                              have henvP1 := bindVals_one hfitsOld hbvP1
                                              -- U Inst 1: vAgg = aggMake wTy [vOld]
                                              have hStepP1 : stepInst S.ctx I envP1 hs1
                                                  (.aggMake (.struct wName) [.op (.var vOld)]) = .ok [.agg [.int 256 oldU]] hs1 := by
                                                have hEvOld : evalOp envP1 (.var vOld) = some (.int 256 oldU) := by
                                                  rw [henvP1]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
                                                simp [stepInst, HSection.ctx, Fe.Sonatina.H.evalAggArg, hEvOld, hwhT, hwFits oldU holdLt]
                                              obtain ⟨envP2, hbvP2, hbmP2⟩ := execBodyM_step_ok hStepP1 ⟨by simp, by simp, by simp, by simp⟩ hbmP1
                                              have hfitsAgg : (Fe.Sonatina.H.Val.agg [.int 256 oldU]).fitsIn S.module.structs (.struct wName) = true :=
                                                hwFits oldU holdLt
                                              have henvP2 := bindVals_one hfitsAgg hbvP2
                                              -- U Inst 2: objStore wTy vObj vAgg
                                              have hRange1 : hs1.range (.ptr eTmp.block 0) 32 = some (.at eTmp.block 0) := by
                                                simp [Fe.Sonatina.H.State.range, hs1, eTmp, Fe.Sonatina.H.allocObj_get?]
                                              set hs2 := hs1.write (.at eTmp.block 0) (Fe.Sonatina.H.Val.int 256 oldU).cells
                                              have hStepP2 : stepInst S.ctx I envP2 hs1
                                                  (.objStore (.struct wName) (.var vObj) (.var vAgg)) = .ok [] hs2 := by
                                                have hEvObj : evalOp envP2 (.var vObj) = some (.ptr eTmp.block 0) := by
                                                  rw [henvP2, henvP1]; simp only [evalOp, envW1, env_get_insert_ne hvObjAgg.symm, env_get_insert_ne hvObjOld.symm, Std.TreeMap.getElem?_insert_self, eTmp]
                                                have hEvAgg : evalOp envP2 (.var vAgg) = some (.agg [.int 256 oldU]) := by
                                                  rw [henvP2]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
                                                simp [stepInst, HSection.ctx, hEvObj, hEvAgg, Fe.Sonatina.H.Val.isScalar,
                                                  hwhT, hwFits oldU holdLt, hwSz, hRange1, agg_int256_cells, hs2]
                                              obtain ⟨envP3, hbvP3, hbmP3⟩ := execBodyM_step_ok hStepP2 ⟨by simp, by simp, by simp, by simp⟩ hbmP2
                                              have hbvP3' := bindVals_nil hbvP3; rw [hbvP3'] at hbmP3
                                              -- Step N block 2 statements 0..4: load storage, aggMake, forward, store root 0, borrow root 0
                                              rcases plLd with ⟨plLdB, plLdP, plLdT⟩
                                              have hplLdB' := pb_eq_cap0 hplLdB; have hplLdP' := path_eq_f00 hplLdP; subst hplLdB' hplLdP'
                                              obtain ⟨tiLd, htiLd, hkiLd⟩ := isIntTy_spec hplLdTy
                                              have hAtP0 : AtStmt frB2_0 nb2 ⟨s2_0, .define vOldN (.load ⟨.capabilityTarget 0, #[.field 0, .field 0], plLdT⟩ mdLd)⟩ :=
                                                mkAtStmt (hfrB2_0_b) (hfrB2_0_bl) (hfrB2_0_st) (hfrB2_0_w) (simpleNoFlags_noFlags hbNoFl) hnb2 (hnb2_stmt 0 _ (by rw [hnb2Stmts]; rfl))
                                              have hbaseP0 : (placeBase P frB2_0 ⟨.capabilityTarget 0, #[.field 0, .field 0], plLdT⟩ : InterpM Env World _) =
                                                  pure (.host .storage slotU none, solSlotTy, [.field 0, .field 0], frB2_0) := by
                                                simp [placeBase, Frame.value, hfrB2_0_0, Frame.valueTy, hfrB2_0_b, hv0_, selectAccess, typeInfo, ht0_, hk0_, pinRef, hpinSol, expectSome_some]
                                              have hSP0 : Steps P (specHost regionLen creations) I ⟨frB2_0 :: rest⟩ s1 w
                                                  ⟨(frB2_0.setVal vOldN (.int oldU)).succ :: rest⟩ s1 w := by
                                                have h := steps_stateLoad P I (regionLen := regionLen) (creations := creations) (rest := rest) (s := s1) (w := w) hAtP0 hbaseP0 hwalk htiLd hkiLd (by simp [hfrB2_0_sz]; omega)
                                                have hvalEq : (Sem.IntTy.mk 256 false).ofPattern (stateVal I .storage w slotU % 2 ^ 256) = (oldU : Int) := by
                                                  have hsv : stateVal I .storage w slotU = oldU := by rw [holdEqW]; rfl
                                                  rw [hsv, Nat.mod_eq_of_lt holdLt]
                                                  dsimp only [Sem.IntTy.ofPattern]; rw [Nat.mod_eq_of_lt holdLt]; rfl
                                                rw [hvalEq] at h
                                                exact h
                                              set frB2_1 := (frB2_0.setVal vOldN (.int oldU)).succ
                                              have hAtP1 : AtStmt frB2_1 nb2 ⟨s2_1, .define vAggN (.aggregateMake aggTy #[opAgg0])⟩ :=
                                                mkAtStmt (by simp [frB2_1, hfrB2_0_b]) (by simp [frB2_1, hfrB2_0_bl]) (by simp [frB2_1, hfrB2_0_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb2 (hnb2_stmt 1 _ (by rw [hnb2Stmts]; rfl))
                                              have hfrB2_1_Old : frB2_1.env[opAgg0.value]? = some (some (.int oldU)) := by
                                                rw [hopAgg0]; simpa [frB2_1] using setVal_env_self (fr := frB2_0) (v := vOldN) (x := .int oldU) (by simp [hfrB2_0_sz]; omega)
                                              have hSP1 := step_define_aggMake1 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                                (s := s1) (w := w) hAtP1 hfrB2_1_Old (by simp [frB2_1, hfrB2_0_sz]; omega)
                                              set frB2_2 := (frB2_1.setVal vAggN (.agg #[.int oldU])).succ
                                              have hAtP2 : AtStmt frB2_2 nb2 ⟨s2_2, .define vFwdN (.forward opFwd)⟩ :=
                                                mkAtStmt (by simp [frB2_2, frB2_1, hfrB2_0_b]) (by simp [frB2_2, frB2_1, hfrB2_0_bl]) (by simp [frB2_2, frB2_1, hfrB2_0_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb2 (hnb2_stmt 2 _ (by rw [hnb2Stmts]; rfl))
                                              have hfrB2_2_Agg : frB2_2.env[opFwd.value]? = some (some (.agg #[.int oldU])) := by
                                                rw [hopFwd]; simpa [frB2_2] using setVal_env_self (fr := frB2_1) (v := vAggN) (x := .agg #[.int oldU]) (by simp [frB2_1, hfrB2_0_sz]; omega)
                                              have hSP2 := step_define_fwd (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                                (s := s1) (w := w) hAtP2 hfrB2_2_Agg (by simp [frB2_2, frB2_1, hfrB2_0_sz]; omega)
                                              set frB2_3 := (frB2_2.setVal vFwdN (.agg #[.int oldU])).succ
                                              rcases plR0 with ⟨plR0B, plR0P, plR0T⟩
                                              have hplR0B' := pb_eq_root0 hplR0B; subst hplR0B'
                                              have hplR0P_nil : plR0P = #[] := Array.isEmpty_iff.mp hplR0P
                                              subst hplR0P_nil
                                              have hAtP3 : AtStmt frB2_3 nb2 ⟨s2_3, .store ⟨.root 0, #[], plR0T⟩ opStore0⟩ :=
                                                mkAtStmt (by simp [frB2_3, frB2_2, frB2_1, hfrB2_0_b]) (by simp [frB2_3, frB2_2, frB2_1, hfrB2_0_bl]) (by simp [frB2_3, frB2_2, frB2_1, hfrB2_0_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb2 (hnb2_stmt 3 _ (by rw [hnb2Stmts]; rfl))
                                              have hfrB2_3_Fwd : frB2_3.env[opStore0.value]? = some (some (.agg #[.int oldU])) := by
                                                rw [hopStore0]; simpa [frB2_3] using setVal_env_self (fr := frB2_2) (v := vFwdN) (x := .agg #[.int oldU]) (by simp [frB2_2, frB2_1, hfrB2_0_sz]; omega)
                                              have hfrB2_3_r0 : frB2_3.roots[0]? = some (some (.cell eTmp.cell [])) :=
                                                setVal_succ_roots0 (by simp [frB2_2, frB2_1, hfrB2_0_b, hr0_]) hrk0
                                                  (setVal_succ_roots0 (by simp [frB2_1, hfrB2_0_b, hr0_]) hrk0
                                                    (setVal_succ_roots0 (by rw [hfrB2_0_b]; exact hr0_) hrk0 hfrB2_0_r0))
                                              have hSP3 := steps_storeCell P (specHost regionLen creations) I (rest := rest) (s := s1) (w := w) hAtP3 (by simp only [frB2_3, frB2_2, frB2_1, Frame.succ_body, Frame.setVal_body, hfrB2_0_b]; exact hr0_) hfrB2_3_r0 hfrB2_3_Fwd (by simp [eTmp, s1])
                                              set s2 := s1.setCell eTmp.cell (.agg #[.int oldU])
                                              set frB2_4 := frB2_3.succ
                                              have hfrB2_4_b : frB2_4.body = b := by simp [frB2_4, frB2_3, frB2_2, frB2_1, hfrB2_0_b]
                                              have hfrB2_4_bl : frB2_4.block = 2 := by simp [frB2_4, frB2_3, frB2_2, frB2_1, hfrB2_0_bl]
                                              have hfrB2_4_st : frB2_4.stmt = 4 := by simp [frB2_4, frB2_3, frB2_2, frB2_1, hfrB2_0_st]
                                              have hfrB2_4_w : frB2_4.work = [] := rfl
                                              have hfrB2_4_sz : frB2_4.env.size = b.values.size := by simp [frB2_4, frB2_3, frB2_2, frB2_1, hfrB2_0_sz]
                                              have hfrB2_4_r0 : frB2_4.roots[0]? = some (some (.cell eTmp.cell [])) := hfrB2_3_r0
                                              have hfrB2_4_0 : frB2_4.env[0]? = some (some (.ref (.host .storage slotU none))) := by
                                                rw [show frB2_4.env = frB2_3.env from rfl]
                                                simp only [frB2_3, frB2_2, frB2_1,
                                                  succ_setVal_env_ne _ hvFwd0.symm, succ_setVal_env_ne _ hvAgg0.symm,
                                                  succ_setVal_env_ne _ hvOld0.symm, hfrB2_0_0]
                                              have hfrB2_4_1 : frB2_4.env[1]? = some (some (.int offU)) := by
                                                rw [show frB2_4.env = frB2_3.env from rfl]
                                                simp only [frB2_3, frB2_2, frB2_1,
                                                  succ_setVal_env_ne _ hvFwd1.symm, succ_setVal_env_ne _ hvAgg1.symm,
                                                  succ_setVal_env_ne _ hvOld1.symm, hfrB2_0_1]
                                              have hfrB2_4_2 : frB2_4.env[2]? = some (some (.int valU)) := by
                                                rw [show frB2_4.env = frB2_3.env from rfl]
                                                simp only [frB2_3, frB2_2, frB2_1,
                                                  succ_setVal_env_ne _ hvFwd2.symm, succ_setVal_env_ne _ hvAgg2.symm,
                                                  succ_setVal_env_ne _ hvOld2.symm, hfrB2_0_2]
                                              have hfrB2_4_pend : frB2_4.pending = none := hfrB2_0_pend
                                              have hfrB2_4_borrows : frB2_4.borrows = #[] := hfrB2_0_borrows
                                              have hfrB2_4_sess : frB2_4.sessions = #[] := hfrB2_0_sess
                                              have hSP0_4 : Steps P (specHost regionLen creations) I ⟨frW0 :: rest⟩ s1 w ⟨frB2_4 :: rest⟩ s2 w :=
                                                hSW_toB2.trans (hSP0.trans (hSP1.trans (hSP2.trans hSP3)))
                                              clear_value frB2_4
                                              rcases plB with ⟨plBB, plBP, plBT⟩
                                              have hplBB' := pb_eq_root0 hplBB; subst hplBB'
                                              have hplBP_nil : plBP = #[] := Array.isEmpty_iff.mp hplBP
                                              subst hplBP_nil
                                              have hAtP4 : AtStmt frB2_4 nb2 ⟨s2_4, .define vBrw (.borrow ⟨.root 0, #[], plBT⟩ .«mut» none)⟩ :=
                                                mkAtStmt (hfrB2_4_b) (hfrB2_4_bl) (hfrB2_4_st) (hfrB2_4_w) (simpleNoFlags_noFlags hbNoFl) hnb2 (hnb2_stmt 4 _ (by rw [hnb2Stmts]; rfl))
                                              have hSP4 := step_define_borrowRoot0 (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                                (s := s2) (w := w) hAtP4 (by rw [hfrB2_4_b]; exact hr0_) hfrB2_4_r0 (by simp [hfrB2_4_sz]; omega)
                                              set frB2_5 := (frB2_4.setVal vBrw (.ref (.cell eTmp.cell []))).succ
                                              have hfrB2_5_0 : frB2_5.env[0]? = some (some (.ref (.host .storage slotU none))) := by
                                                simp only [frB2_5, succ_setVal_env_ne _ hvBrw0.symm, hfrB2_4_0]
                                              have hfrB2_5_1 : frB2_5.env[1]? = some (some (.int offU)) := by
                                                simp only [frB2_5, succ_setVal_env_ne _ hvBrw1.symm, hfrB2_4_1]
                                              have hfrB2_5_2 : frB2_5.env[2]? = some (some (.int valU)) := by
                                                simp only [frB2_5, succ_setVal_env_ne _ hvBrw2.symm, hfrB2_4_2]
                                              have hfrB2_5_Brw : frB2_5.env[vBrw]? = some (some (.ref (.cell eTmp.cell []))) := by
                                                simpa [frB2_5] using setVal_env_self (fr := frB2_4) (v := vBrw) (x := .ref (.cell eTmp.cell [])) (by simp [hfrB2_4_sz]; omega)
                                              obtain ⟨hRel2, hs2Sz, hs2Ne⟩ := StRel.writeSingleWordObj hRel1 heTmp1 rfl rfl holdLt
                                              have hcell2 : s2.cells[eTmp.cell]? = some (some (.agg #[.int oldU])) :=
                                                setCell_self (by simp [s1, eTmp])
                                              -- U Inst 3: call setU [vObj, vOff, vVal]
                                              have hAtP5 : AtStmt frB2_5 nb2 ⟨s2_5, .define vCallRes (.call csSet setN #[oSet0, oSet1, oSet2] #[])⟩ :=
                                                mkAtStmt (by simp [frB2_5, hfrB2_4_b]) (by simp [frB2_5, hfrB2_4_bl]) (by simp [frB2_5, hfrB2_4_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb2 (hnb2_stmt 5 _ (by rw [hnb2Stmts]; rfl))
                                              have hArgsSetN : (#[oSet0, oSet1, oSet2] : Array Operand).mapM (fun o => frB2_5.value o.value) =
                                                  (pure #[.ref (.cell eTmp.cell []), .int offU, .int valU] : InterpM Env World (Array Value)) := by
                                                exact array_mapM_pure3 (by simp [Frame.value, hoSet0, hfrB2_5_Brw]) (by simp [Frame.value, hoSet1, hfrB2_5_1]) (by simp [Frame.value, hoSet2, hfrB2_5_2])
                                              have hArgsSetU : ([Fe.Sonatina.Operand.var vObj, .var vOff, .var vVal]).mapM (evalOp envP2) =
                                                  some [.ptr eTmp.block 0, .int 256 offU, .int bits valU] := by
                                                have hE0 : evalOp envP2 (.var vObj) = some (.ptr eTmp.block 0) := by
                                                  rw [henvP2, henvP1]; simp only [evalOp, envW1, env_get_insert_ne hvObjAgg.symm, env_get_insert_ne hvObjOld.symm, Std.TreeMap.getElem?_insert_self, eTmp]
                                                have hE1 : evalOp envP2 (.var vOff) = some (.int 256 offU) := by
                                                  rw [henvP2, henvP1]; simp only [evalOp, envW1, envW0, env_get_insert_ne hvOffAgg.symm, env_get_insert_ne hvOffOld.symm,
                                                    env_get_insert_ne hvObjOff, env_get_insert_ne hvOffVal.symm, Std.TreeMap.getElem?_insert_self]
                                                have hE2 : evalOp envP2 (.var vVal) = some (.int bits valU) := by
                                                  rw [henvP2, henvP1]; simp only [evalOp, envW1, envW0, env_get_insert_ne hvValAgg.symm, env_get_insert_ne hvValOld.symm,
                                                    env_get_insert_ne hvObjVal, Std.TreeMap.getElem?_insert_self]
                                                simp only [List.mapM_cons, List.mapM_nil, hE0, hE1, hE2, Bind.bind, Option.bind, Pure.pure]
                                              have hSetBodySome : (Fe.Link2.Events.bodyOf P setN).isSome = true := by
                                                cases hbn : Fe.Link2.Events.bodyOf P setN with
                                                | some _ => rfl
                                                | none =>
                                                  unfold solWordSetRecOk at hWordSetOk
                                                  cases hbu : uSingleBlock? S.module setU <;> simp [hbu, hbn] at hWordSetOk
                                              have hCallSet := execBodyM_call_exec hArgsSetU hbmP3
                                              have hbud1 : budgetOf B r.symbol > 0 → G1.req0 + G1.spent + budgetOf B r.symbol < heapBudget := hbud
                                              rcases hCallSet with ⟨valsSet, hs3, envP4, hRunSet, hbvSet, hbmP4⟩ | ⟨out, rfl, hRunSet⟩
                                              · -- SolWord::set returned
                                                have hWS := solWordSet_sound (rest := { frB2_5 with work := [], pending := some ⟨.define vCallRes, #[]⟩ } :: rest)
                                                  hWordSetOk hM hbud1 heTmp1 rfl rfl hcell2 hoffLt hvalLt hRel2 hRunSet
                                                obtain ⟨G3, s3, w3, newVal, hG1_le_G3, hG3sp, hs2_le_s3, hKeep3, hNoNew3, hAlive3, hRetSet, hValsSet, hNewLt, hcell3, hRel3⟩ :=
                                                  hWS.1 valsSet hs3 rfl
                                                subst hValsSet
                                                have hbvSet' := bindVals_nil hbvSet; rw [hbvSet'] at hbmP4
                                                have heTmp3 : eTmp ∈ G3.objs := hG1_le_G3.1 eTmp heTmp1
                                                -- U Inst 4: vP0 = objProj wTy vObj [0]
                                                have hStepP4 : stepInst S.ctx I envP2 hs3
                                                    (.objProj (.struct wName) (.var vObj) [.imm 256 0]) = .ok [.ptr eTmp.block 0] hs3 := by
                                                  have hEvObj : evalOp envP2 (.var vObj) = some (.ptr eTmp.block 0) := by
                                                    rw [henvP2, henvP1]; simp only [evalOp, envW1, env_get_insert_ne hvObjAgg.symm, env_get_insert_ne hvObjOld.symm, Std.TreeMap.getElem?_insert_self, eTmp]
                                                  simp [stepInst, HSection.ctx, hEvObj, show [Fe.Sonatina.Operand.imm 256 0].mapM (evalOp _) = some [.int 256 0] from rfl, hwGep, Fe.Sonatina.H.Val.isScalar]
                                                obtain ⟨envP5, hbvP5, hbmP5⟩ := execBodyM_step_ok hStepP4 ⟨by simp, by simp, by simp, by simp⟩ hbmP4
                                                have hfitsP0 : (Fe.Sonatina.H.Val.ptr eTmp.block 0).fitsIn S.module.structs (.objRef (.int 256)) = true := by
                                                  simp [Fe.Sonatina.H.Val.fitsIn]
                                                have henvP5 := bindVals_one hfitsP0 hbvP5
                                                -- U Inst 5: vNew = objLoad (.int 256) vP0
                                                obtain ⟨_, _, hwr3, hrange3, hload3⟩ :=
                                                  StRel.loadSingleWordObj hRel3 heTmp3 rfl rfl hcell3
                                                have hStepP5 : stepInst S.ctx I envP5 hs3
                                                    (.objLoad (.int 256) (.var vP0)) = .ok [.int 256 newVal] hs3 := by
                                                  have hEvP0 : evalOp envP5 (.var vP0) = some (.ptr eTmp.block 0) := by
                                                    rw [henvP5]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
                                                  have hht256 : Fe.Sonatina.H.Ty.hType S.ctx.structs Fe.Sonatina.H.sizeFuel (.int 256) = true := rfl
                                                  have hsz256 : Fe.Sonatina.H.sizeOf S.ctx.structs Fe.Sonatina.H.sizeFuel (.int 256) = some 32 := rfl
                                                  simp [stepInst, hEvP0, Fe.Sonatina.H.Val.isScalar, hht256, hsz256,
                                                    hrange3, hwr3, Fe.Sonatina.H.State.loadTy, hload3, Int.toNat_natCast]
                                                obtain ⟨envP6, hbvP6, hbmP6⟩ := execBodyM_step_ok hStepP5 ⟨by simp, by simp, by simp, by simp⟩ hbmP5
                                                have hfitsNew : (Fe.Sonatina.H.Val.int 256 newVal).fitsIn S.module.structs (.int 256) = true := by
                                                  simpa [Fe.Sonatina.H.Val.fitsIn] using hNewLt
                                                have henvP6 := bindVals_one hfitsNew hbvP6
                                                -- Step N across Call + end + load (root 0).field 0
                                                have hSP5 := steps_call_body_define hAtP5 hArgsSetN hSetBodySome
                                                  (by simp [frB2_5, hfrB2_4_sz]; omega) (by simp [frB2_5, hfrB2_4_pend]) hRetSet
                                                set frB2_6 := (frB2_5.setVal vCallRes .unit).succ
                                                have hAtP6 : AtStmt frB2_6 nb2 ⟨s2_6, .«end» acc⟩ :=
                                                  mkAtStmt (by simp [frB2_6, frB2_5, hfrB2_4_b]) (by simp [frB2_6, frB2_5, hfrB2_4_bl]) (by simp [frB2_6, frB2_5, hfrB2_4_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb2 (hnb2_stmt 6 _ (by rw [hnb2Stmts]; rfl))
                                                have hSP6 : Steps P (specHost regionLen creations) I ⟨frB2_6 :: rest⟩ s3 w3 ⟨frB2_6.succ :: rest⟩ s3 w3 :=
                                                  .single (stepTo_end P (specHost regionLen creations) I hAtP6 (by simp [frB2_6, frB2_5, hfrB2_4_sess]) (by simp [frB2_6, frB2_5, hfrB2_4_borrows]))
                                                set frB2_7 := frB2_6.succ
                                                rcases plR0f with ⟨plR0fB, plR0fP, plR0fT⟩
                                                have hplR0fB' := pb_eq_root0 hplR0fB; have hplR0fP' := path_eq_f0 hplR0fP; subst hplR0fB' hplR0fP'
                                                have hAtP7 : AtStmt frB2_7 nb2 ⟨s2_7, .define vLd2 (.load ⟨.root 0, #[.field 0], plR0fT⟩ mdLd2)⟩ :=
                                                  mkAtStmt (by simp [frB2_7, frB2_6, frB2_5, hfrB2_4_b]) (by simp [frB2_7, frB2_6, frB2_5, hfrB2_4_bl]) (by simp [frB2_7, frB2_6, frB2_5, hfrB2_4_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb2 (hnb2_stmt 7 _ (by rw [hnb2Stmts]; rfl))
                                                have hfrB2_7_r0 : frB2_7.roots[0]? = some (some (.cell eTmp.cell [])) := by
                                                  change frB2_6.roots[0]? = some (some (.cell eTmp.cell []))
                                                  exact setVal_succ_roots0 (by simp [frB2_5, hfrB2_4_b, hr0_]) hrk0
                                                    (setVal_succ_roots0 (by rw [hfrB2_4_b]; exact hr0_) hrk0 hfrB2_4_r0)
                                                have hSP7 := steps_loadCell1 P (specHost regionLen creations) I (part := f0W.ty) (y := .int newVal) (rest := rest) (s := s3) (w := w3) hAtP7 (by simp only [frB2_7, frB2_6, frB2_5, Frame.succ_body, Frame.setVal_body, hfrB2_4_b]; exact hr0_) hfrB2_7_r0 hwsW
                                                  (by rw [fieldTys, hwkW]; simp) hcell3 (by simp [Value.get])
                                                  (by simp [frB2_7, frB2_6, frB2_5, hfrB2_4_sz]; omega)
                                                set frB2_8 := (frB2_7.setVal vLd2 (.int newVal)).succ
                                                have hfrB2_8_b : frB2_8.body = b := by simp [frB2_8, frB2_7, frB2_6, frB2_5, hfrB2_4_b]
                                                have hfrB2_8_bl : frB2_8.block = 2 := by simp [frB2_8, frB2_7, frB2_6, frB2_5, hfrB2_4_bl]
                                                have hfrB2_8_st : frB2_8.stmt = 8 := by simp [frB2_8, frB2_7, frB2_6, frB2_5, hfrB2_4_st]
                                                have hfrB2_8_w : frB2_8.work = [] := rfl
                                                have hfrB2_8_sz : frB2_8.env.size = b.values.size := by simp [frB2_8, frB2_7, frB2_6, frB2_5, hfrB2_4_sz]
                                                have hfrB2_8_0 : frB2_8.env[0]? = some (some (.ref (.host .storage slotU none))) := by
                                                  rw [show frB2_8.env[0]? = frB2_7.env[0]? from succ_setVal_env_ne _ hvLd2_0.symm,
                                                    show frB2_7.env = frB2_6.env from rfl,
                                                    show frB2_6.env[0]? = frB2_5.env[0]? from succ_setVal_env_ne _ hvCR0.symm]
                                                  exact hfrB2_5_0
                                                have hfrB2_8_New : frB2_8.env[svLd2.value]? = some (some (.int newVal)) := by
                                                  rw [hsvLd2]; simpa [frB2_8] using setVal_env_self (fr := frB2_7) (v := vLd2) (x := .int newVal) (by simp [frB2_7, frB2_6, frB2_5, hfrB2_4_sz]; omega)
                                                have hfrB2_8_pend : frB2_8.pending = none := hfrB2_4_pend
                                                have hfrB2_8_borrows : frB2_8.borrows = #[] := hfrB2_4_borrows
                                                have hfrB2_8_sess : frB2_8.sessions = #[] := hfrB2_4_sess
                                                have hSP0_8 : Steps P (specHost regionLen creations) I ⟨frW0 :: rest⟩ s1 w ⟨frB2_8 :: rest⟩ s3 w3 :=
                                                  hSP0_4.trans (hSP4.trans (hSP5.trans (hSP6.trans hSP7)))
                                                clear_value frB2_8
                                                -- U Inst 6 & N stmt 8: evm.sstore vSlot vNew (cases on I.perm!)
                                                rcases plSt with ⟨plStB, plStP, plStT⟩
                                                have hplStB' := pb_eq_cap0 hplStB; have hplStP' := path_eq_f00 hplStP; subst hplStB' hplStP'
                                                obtain ⟨tiSt, htiSt, hkiSt⟩ := isIntTy_spec hplStTy
                                                have hAtP8 : AtStmt frB2_8 nb2 ⟨s2_8, .store ⟨.capabilityTarget 0, #[.field 0, .field 0], plStT⟩ svLd2⟩ :=
                                                  mkAtStmt (hfrB2_8_b) (hfrB2_8_bl) (hfrB2_8_st) (hfrB2_8_w) (simpleNoFlags_noFlags hbNoFl) hnb2 (hnb2_stmt 8 _ (by rw [hnb2Stmts]; rfl))

                                                have hbaseP8 : (placeBase P frB2_8 ⟨.capabilityTarget 0, #[.field 0, .field 0], plStT⟩ : InterpM Env World _) =
                                                    pure (.host .storage slotU none, solSlotTy, [.field 0, .field 0], frB2_8) := by
                                                  simp [placeBase, Frame.value, hfrB2_8_0, Frame.valueTy, hfrB2_8_b, hv0_, selectAccess, typeInfo, ht0_, hk0_, pinRef, hpinSol, expectSome_some]
                                                have hSP8 := steps_stateStore P I (regionLen := regionLen) (creations := creations) (rest := rest) (s := s3) (w := w3) hAtP8 hbaseP8 hwalk htiSt hkiSt hfrB2_8_New
                                                have hEvSlot2 : evalOp envP6 (.var vSlot) = some (.int 256 slotU) := by
                                                  rw [henvP6, henvP5, henvP2, henvP1]
                                                  simp only [evalOp, envW1, envW0, env_get_insert_ne hvSlotNew.symm, env_get_insert_ne hvSlotP0.symm,
                                                    env_get_insert_ne hvSlotAgg.symm, env_get_insert_ne hvSlotOld.symm, env_get_insert_ne hvObjSlot,
                                                    env_get_insert_ne hvSlotVal.symm, env_get_insert_ne hvSlotOff.symm, Std.TreeMap.getElem?_insert_self]
                                                have hEvNew2 : evalOp envP6 (.var vNew) = some (.int 256 newVal) := by
                                                  rw [henvP6]; simp only [evalOp, Std.TreeMap.getElem?_insert_self]
                                                have hSstoreU := stepInst_sstore (c := S.ctx) (I := I) (st := hs3) hEvSlot2 hEvNew2
                                                cases hperm : I.perm with
                                                | false =>
                                                  rw [hperm] at hSstoreU
                                                  simp only [Bool.false_eq_true, ↓reduceIte] at hSstoreU
                                                  have hBoStatic : bo = .halt (.ends (.error .static)) := by
                                                    cases hbmP6 with
                                                    | step hi _ _ => rw [hSstoreU] at hi; cases hi
                                                    | exit hi => rw [hSstoreU] at hi; cases hi; rfl
                                                    | ub hi => rw [hSstoreU] at hi; cases hi
                                                    | alloca hsi _ _ _ _ _ => cases hsi
                                                    | objAlloc hsi _ _ _ _ _ => cases hsi
                                                    | malloc hsi _ _ _ _ _ _ _ => cases hsi
                                                    | exhausted hsi _ _ _ => cases hsi
                                                    | call hsi _ _ _ _ _ => cases hsi
                                                    | callHalt hsi _ _ _ => cases hsi
                                                  subst hBoStatic
                                                  refine ⟨fun _ _ heq => (by cases heq), fun out heq _ => ?_⟩
                                                  cases heq
                                                  obtain ⟨m, hstM, hExitM⟩ := hSP8.2 hperm
                                                  have hPre := hSP0_8
                                                  exact ⟨.static, .inr ⟨frW0, s1, w, m, s3, w3, hentW, hPre.trans hstM, hExitM⟩, ⟨.static, rfl, .static⟩⟩
                                                | true =>
                                                  rw [hperm] at hSstoreU
                                                  simp only [↓reduceIte] at hSstoreU
                                                  obtain ⟨envP7, hbvP7, hbmP7⟩ := execBodyM_step_ok hSstoreU ⟨by simp, by simp, by simp, by simp⟩ hbmP6
                                                  cases hbmP7
                                                  have hSP8t := hSP8.1 hperm
                                                  have hpatNew : (Sem.IntTy.mk 256 false).pattern (newVal : Int) = newVal := by
                                                    simp only [Sem.IntTy.pattern]
                                                    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hNewLt)]
                                                    simp
                                                  have hStateStoredEq : stateStored I .storage w3 slotU ((Sem.IntTy.mk 256 false).pattern (newVal : Int)) = stored I w3 slotU newVal := by
                                                    simp [stateStored, hpatNew]
                                                  rw [hStateStoredEq] at hSP8t
                                                  set w4 := stored I w3 slotU newVal
                                                  set frB2_9 := frB2_8.succ
                                                  have hAtP9 : AtStmt frB2_9 nb2 ⟨s2_9, .define vU0 (.const (.value .unit))⟩ :=
                                                    mkAtStmt (by simp [frB2_9, hfrB2_8_b]) (by simp [frB2_9, hfrB2_8_bl]) (by simp [frB2_9, hfrB2_8_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb2 (hnb2_stmt 9 _ (by rw [hnb2Stmts]; rfl))
                                                  have hSP9 := step_define_unit (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                                    (s := s3) (w := w4) hAtP9 (by simp [frB2_9, hfrB2_8_sz]; omega)
                                                  set frB2_10 := (frB2_9.setVal vU0 .unit).succ
                                                  have hAtP10 : AtStmt frB2_10 nb2 ⟨s2_10, .define vU1 (.forward opU)⟩ :=
                                                    mkAtStmt (by simp [frB2_10, frB2_9, hfrB2_8_b]) (by simp [frB2_10, frB2_9, hfrB2_8_bl]) (by simp [frB2_10, frB2_9, hfrB2_8_st]) (rfl) (simpleNoFlags_noFlags hbNoFl) hnb2 (hnb2_stmt 10 _ (by rw [hnb2Stmts]; rfl))
                                                  have hfrB2_10_U0 : frB2_10.env[opU.value]? = some (some .unit) := by
                                                    rw [hopU]; simpa [frB2_10] using setVal_env_self (fr := frB2_9) (v := vU0) (x := .unit) (by simp [frB2_9, hfrB2_8_sz]; omega)
                                                  have hSP10 := step_define_fwd (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                                                    (s := s3) (w := w4) hAtP10 hfrB2_10_U0 (by simp [frB2_10, frB2_9, hfrB2_8_sz]; omega)
                                                  set frB2_11 := (frB2_10.setVal vU1 .unit).succ
                                                  let frB3_0 : Frame := frB2_11.goto 3
                                                  have hSP_goto3 : StepTo P (specHost regionLen creations) I ⟨frB2_11 :: rest⟩ s3 w4 ⟨frB3_0 :: rest⟩ s3 w4 := by
                                                    have hstNone : nb2.statements[frB2_11.stmt]? = none := by
                                                      rw [show frB2_11.stmt = 11 by simp [frB2_11, frB2_10, frB2_9, hfrB2_8_st], ← Array.getElem?_toList, hnb2Stmts]; rfl
                                                    have hnb3P' : nb3.params.toList = [] := by
                                                      cases hp : nb3.params.toList with | nil => rfl | cons _ _ => simp [Array.isEmpty, ← Array.length_toList, hp] at hnb3P
                                                    have hnb3Psz : nb3.params.size = 0 := by simp [← Array.length_toList, hnb3P']
                                                    have hgt := stepTo_goto (P := P) (host := specHost regionLen creations) (I := I)
                                                      (fr := frB2_11) (blk := nb2) (blkT := nb3) (t := ⟨3, #[]⟩) (vs := []) (rest := rest) (s := s3) (w := w4)
                                                      ⟨by simp [frB2_11, frB2_10, frB2_9, hfrB2_8_b]; exact simpleNoFlags_noFlags hbNoFl, by simp [frB2_11, frB2_10, frB2_9, hfrB2_8_b, hfrB2_8_bl, hnb2], hstNone, rfl⟩ hnb2Term (by simp [frB2_11, frB2_10, frB2_9, hfrB2_8_b, hnb3])
                                                      (by simp [hnb3Psz]) (by intro v hv; rw [← Array.mem_toList_iff, hnb3P'] at hv; cases hv)
                                                      (by rfl) (by intro _ _ _ _ h; cases h)
                                                    simpa [Frame.jumpArgs, Frame.goto, hnb3P', frB3_0] using hgt
                                                  have hAtRetW : AtReturn frB3_0 .unit := by
                                                    have hfrB3_b : frB3_0.body = b := by simp [frB3_0, Frame.goto, frB2_11, frB2_10, frB2_9, hfrB2_8_b]
                                                    refine ⟨rfl, hfrB2_8_sess, hfrB2_8_borrows, fun s' => by rw [hNoFlUpd _ _ hfrB3_b]; rfl, nb3, none, by rw [hfrB3_b]; exact hnb3, ?_, hnb3Term, rfl⟩
                                                    have hnb3St' : nb3.statements = #[] := Array.isEmpty_iff.mp hnb3St
                                                    simp [hnb3St', frB3_0]
                                                  have hAllStepsW : Steps P (specHost regionLen creations) I ⟨frW0 :: rest⟩ s1 w ⟨frB3_0 :: rest⟩ s3 w4 :=
                                                    hSP0_8.trans (hSP8t.trans (hSP9.trans (hSP10.trans (.single hSP_goto3))))
                                                  have hRel4 : StRel G3 s3 w4 { hs3 with world := stored I hs3.world slotU newVal } :=
                                                    StRel.setWorld hRel3 (by
                                                      obtain ⟨ha, hl, hr, hf, hc⟩ := hRel3.world
                                                      exact ⟨by simp [w4, stored, ha], hl, hr, hf, hc⟩)
                                                      (by simp [w4, stored]) rfl rfl
                                                  have hG_le_G3 : G ≤ G3 := W.le_trans hG_le_G1 hG1_le_G3
                                                  have hk_final : CellsKeep s.cells.size s s3 G G3 := by
                                                    have hs1Sz : s1.cells.size = s.cells.size + 1 := by simp [s1]
                                                    have hs2Sz1 : s2.cells.size = s.cells.size + 1 := by rw [hs2Sz, hs1Sz]
                                                    refine ⟨by omega, ?_, ?_, ?_⟩
                                                    · intro id hid hok0
                                                      have hneTmp : id ≠ eTmp.cell := by simp [eTmp]; omega
                                                      have hok1 : id ∈ G1.frozen ∨ ¬ ∃ e ∈ G1.objs, e.cell = id := by
                                                        rcases hok0 with hfr | hno
                                                        · exact .inl hfr
                                                        · exact .inr fun ⟨e, he, hc⟩ => by
                                                            rcases List.mem_cons.mp he with rfl | he1
                                                            · exact hneTmp hc.symm
                                                            · exact hno ⟨e, he1, hc⟩
                                                      have hid2 : id < s2.cells.size := by omega
                                                      rw [hKeep3 id hid2 hneTmp hok1, hs2Ne id hneTmp]
                                                      exact hk_s_s1.2.1 id hid hok0
                                                    · intro e he hlt
                                                      have hlt2 : e.cell < s2.cells.size := by omega
                                                      obtain ⟨e1, he1, hc1⟩ := hNoNew3 e he hlt2
                                                      obtain ⟨e0, he0, hc0⟩ := hk_s_s1.2.2.1 e1 he1 (hc1 ▸ hlt)
                                                      exact ⟨e0, he0, hc0.trans hc1⟩
                                                    · intro id hid x hx
                                                      have hneTmp : id ≠ eTmp.cell := by simp [eTmp]; omega
                                                      have hid2 : id < s2.cells.size := by omega
                                                      have hs1id : s1.cells[id]? = s.cells[id]? := by simp [s1, Array.getElem?_push_lt hid]
                                                      exact hAlive3 id hid2 x (by rw [hs2Ne id hneTmp, hs1id]; exact hx)
                                                  refine ⟨fun envF hsF heq => ?_, fun _ heq _ => by cases heq⟩
                                                  cases heq
                                                  exact ⟨G3, s3, w4, hG_le_G3, hG3sp, hk_final,
                                                    ⟨frW0, s1, w, frB3_0, hentW, hAllStepsW, hAtRetW⟩, hRel4⟩
                                              · -- SolWord::set halted!
                                                refine ⟨fun _ _ heq => (by cases heq), fun out' heq hq => ?_⟩
                                                cases heq
                                                have hWS := solWordSet_sound (rest := { frB2_5 with work := [], pending := some ⟨.define vCallRes, #[]⟩ } :: rest)
                                                  hWordSetOk hM hbud1 heTmp1 rfl rfl hcell2 hoffLt hvalLt hRel2 hRunSet
                                                have hq5 := quietB_park_simple (v := vCallRes) hAtP5 (by exact hfrB2_4_borrows) (by exact hfrB2_4_sess) hq
                                                obtain ⟨e, hex, hm⟩ := hWS.2 out rfl hq5
                                                obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exits hAtP5 hArgsSetN hSetBodySome hex
                                                have hPre := hSP0_4.trans hSP4
                                                exact ⟨e, .inr ⟨frW0, s1, w, m, sm, wm, hentW, hPre.trans hstEx, hExit⟩, hm⟩
                                            -- Now invert ExecBlocksM hrPart on bPart!
                                            cases hrPart with
                                            | bodyHalt hb' he' hbmP =>
                                              rw [hbPart_] at hb'; cases hb'
                                              have hx := hEnvPart _ he'; subst hx
                                              refine ⟨fun _ _ heq => (by cases heq), fun out' heq hq => ?_⟩
                                              cases heq
                                              exact (hPartMain hbmP).2 _ rfl hq
                                            | ret hb' he' hbmP ht' =>
                                              rw [hbPart_] at hb'; cases hb'
                                              rw [hbPartTerm] at ht'; simp [stepTerm] at ht'
                                            | halt hb' he' hbmP ht' =>
                                              rw [hbPart_] at hb'; cases hb'
                                              rw [hbPartTerm] at ht'; simp [stepTerm] at ht'
                                            | goto hb' he' hbmP ht' hrEnd =>
                                              rw [hbPart_] at hb'; cases hb'
                                              have hx := hEnvPart _ he'; subst hx
                                              rw [hbPartTerm] at ht'; simp [stepTerm] at ht'; subst ht'
                                              have hoEnd := reachesEmptyRetM hReachEnd hrEnd
                                              subst hoEnd
                                              refine ⟨fun vals hs' heq => ?_, fun _ heq _ => by cases heq⟩
                                              cases heq
                                              obtain ⟨G', s', w', hGle, hGsp, hKeep, hRet, hRel'⟩ := (hPartMain hbmP).1 _ _ rfl
                                              exact ⟨G', .unit, s', w', hGle, hGsp, hKeep, hRet, by rw [hret]; trivial, hRel'⟩
                                    | _ => simp [ValRel] at hv0Rel
                                  | _ => simp [ValRel] at hv0Rel
                                | _ => simp [ValRel] at hv0Rel

theorem solSlotWriteRecOk_body {B : Budgets} {P : Program} {U : HModule} {fns : List FnRec} {r : FnRec}
    (h : solSlotWriteRecOk B P U fns r = true) :
    ∃ f func owner proj dimpl res body,
      r.func? = some f ∧ P.funcs[f]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  unfold solSlotWriteRecOk at h
  split at h; swap; · cases h
  rename_i fid ps bits horig _ _
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, hrest⟩ := h
  cases huf : U.func? r.symbol with
  | none => simp [huf] at hrest
  | some _ =>
    cases hbn : Fe.Link2.Events.bodyOf P fid with
    | none => simp [huf, hbn] at hrest
    | some body =>
      unfold Fe.Link2.Events.bodyOf Fe.Link2.nBodyOf at hbn
      cases hfn : P.funcs[fid]? with
      | none => simp [hfn] at hbn
      | some fn =>
        rw [hfn] at hbn
        cases hfk : fn.kind with
        | intrinsic _ _ => simp [hfk] at hbn
        | body ow pr di rs b' =>
          simp only [hfk, Option.some.injEq] at hbn
          exact ⟨fid, fn, ow, pr, di, rs, b', by simp [FnRec.func?, horig], hfn, hfk⟩

end Fe.Link2.SolSlotWrite
