import Fe.Sonatina.Link2.BytesDecodeHelpers

/-!
# Soundness for `core::abi::{Bytes,DynString}::decode_from[_bounded]<CallData>`

Whole-function recognizer (`bytesDecodeRecOk`) and soundness proof (`bytesDecodeRec_sound`) for:
- `<{Bytes,DynString} as Decode<Sol>>::decode_from_bounded<CallData>(input : view CallData, pos : u256, input_len : u256)`
- `<{Bytes,DynString} as Decode<Sol>>::decode_from<CallData>(input : view CallData, pos : u256)`

Allocates `encSize = 32 + ((len + 31) / 32) * 32 < 2^64` bytes on the EVM heap (budget `2^64`),
zeroes the trailing 32-byte word `[encSize - 32, encSize)`, copies `[0, 32 + len)` from calldata,
and returns the validated `Bytes` / `DynString` aggregate related via `ValRel G' s' .dynString`.
-/

namespace Fe.Link2.BytesDecode

open Ethereum Ethereum.EVM Fe Fe.IR Fe.Sem Fe.EVM Fe.Link2 Fe.Link2.Events Fe.Link2.DynString
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HSection HModule HFunc HBlock BOut FOut MByte
  ExecBody ExecBlocks ExecFunc stepInst stepTerm evalOp bindVals)

/-! ## Section 1: Small Helpers for `CallData::len` and Entry Materialization -/

private theorem stRel_pushCell_fresh {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {v : Option Value} {ty : TypeId} (hrel : StRel G s w st) :
    StRel G { s with cells := s.cells.push v, tys := s.tys.push ty } w st :=
  hrel.keepCells ⟨by simp,
    fun i hi _ => by dsimp only; rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi],
    fun e he _ => ⟨e, he, rfl⟩,
    fun i hi x hx => ⟨x, by dsimp only; rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi]; exact hx⟩⟩

private theorem cellsKeep_pushCell_some {base : Nat} {s : InterpState} {G : W}
    {v : Value} {ty : TypeId} (hle : base ≤ s.cells.size) :
    CellsKeep base s { s with cells := s.cells.push (some v), tys := s.tys.push ty } G G :=
  ⟨by simp,
   fun i hi _ => by
     have hlt := Nat.lt_of_lt_of_le hi hle
     dsimp only; rw [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt],
   fun e he _ => ⟨e, he, rfl⟩,
   fun i hi x hx => ⟨x, by
     have hlt := Nat.lt_of_lt_of_le hi hle
     dsimp only; rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]; exact hx⟩⟩

private theorem cellsKeep_sameCells_grow {base : Nat} {s : InterpState} {G G' : W}
    (_hle : G ≤ G') (hobjs : G'.objs = G.objs) :
    CellsKeep base s s G G' :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun e he _ => ⟨e, hobjs ▸ he, rfl⟩, fun _ _ x hx => ⟨x, hx⟩⟩

private theorem cellsKeep_trans_objs {base : Nat} {s0 s1 : InterpState} {G G' : W}
    (h1 : CellsKeep base s0 s1 G G) (h2 : G'.objs = G.objs) :
    CellsKeep base s0 s1 G G' :=
  ⟨h1.1, h1.2.1, fun e he hi => h1.2.2.1 e (h2 ▸ he) hi, h1.2.2.2⟩

private theorem inputTarget_value_eq {a b : Nat}
    (h : (Fe.IR.InputTarget.value a == Fe.IR.InputTarget.value b) = true) : a = b := by
  have h' : (a == b) = true := h
  exact beq_iff_eq.mp h'

private theorem step_goto_one_arg {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk tgtBlk : Block} {tgt : Fe.IR.Successor} {p0 : ValueId} {a0 : Fe.IR.Operand}
    {val : Value} {rest : List Frame} {s : InterpState} {w : World}
    (hfl : NoFlags fr.body) (hblk : fr.body.blocks[fr.block]? = some blk)
    (hst : blk.statements[fr.stmt]? = none) (hw : fr.work = [])
    (htm : blk.terminator = .goto tgt) (htblk : fr.body.blocks[tgt.block]? = some tgtBlk)
    (hp : tgtBlk.params = #[p0]) (ha : tgt.args = #[a0])
    (hval : fr.env[a0.value]? = some (some val)) (hp0Lt : p0 < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.jumpArgs tgt.block [p0] [val]) :: rest⟩ s w :=
  step_goto_one_ds hfl hblk hst hw htm htblk hp ha hval hp0Lt

@[simp] private theorem jumpArgs_one_body (fr : Frame) (b : BlockId) (p : ValueId) (v : Value) :
    (fr.jumpArgs b [p] [v]).body = fr.body := rfl
@[simp] private theorem jumpArgs_one_block (fr : Frame) (b : BlockId) (p : ValueId) (v : Value) :
    (fr.jumpArgs b [p] [v]).block = b := rfl
@[simp] private theorem jumpArgs_one_stmt (fr : Frame) (b : BlockId) (p : ValueId) (v : Value) :
    (fr.jumpArgs b [p] [v]).stmt = 0 := rfl
@[simp] private theorem jumpArgs_one_work (fr : Frame) (b : BlockId) (p : ValueId) (v : Value) :
    (fr.jumpArgs b [p] [v]).work = [] := rfl
@[simp] private theorem jumpArgs_one_sessions (fr : Frame) (b : BlockId) (p : ValueId) (v : Value) :
    (fr.jumpArgs b [p] [v]).sessions = fr.sessions := rfl
@[simp] private theorem jumpArgs_one_borrows (fr : Frame) (b : BlockId) (p : ValueId) (v : Value) :
    (fr.jumpArgs b [p] [v]).borrows = fr.borrows := rfl
@[simp] private theorem jumpArgs_one_pending (fr : Frame) (b : BlockId) (p : ValueId) (v : Value) :
    (fr.jumpArgs b [p] [v]).pending = fr.pending := rfl
@[simp] private theorem jumpArgs_one_env (fr : Frame) (b : BlockId) (p : ValueId) (v : Value) :
    (fr.jumpArgs b [p] [v]).env = (fr.setVal p v).env := rfl

private theorem hblocks_phi1_next {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {blk : HBlock} {dst : Nat} {ty : Fe.Sonatina.Ty} {arms : List (Fe.Sonatina.Operand × Nat)}
    {prev bid : Nat} {st : Fe.Sonatina.H.State} {o : FOut} {op : Fe.Sonatina.Operand} {v : Fe.Sonatina.H.Val}
    (hb : f.block? bid = some blk)
    (hph : blk.phis = [⟨dst, ty, arms⟩])
    (harm : arms.find? (fun a => a.2 == prev) = some (op, prev))
    (hev : evalOp env op = some v) (hfit : v.fitsIn S.module.structs ty = true)
    (hblks : ExecBlocks S I f env (some prev) bid st o) :
    ∃ bo, ExecBody S I (env.insert dst v) blk.body st bo ∧
      match bo with
      | .cont env' st' =>
        (∃ d, stepTerm I env' st' blk.term = .goto d ∧ ExecBlocks S I f env' (some bid) d st' o) ∨
        (∃ vs, stepTerm I env' st' blk.term = .ret vs ∧ o = .ret vs st') ∨
        (∃ out, stepTerm I env' st' blk.term = .halt out ∧ o = .halt out)
      | .halt out => o = .halt out := by
  have hstep : ∀ env1, Fe.Sonatina.H.enter S.module.structs env (some prev) blk = some env1 →
      env1 = env.insert dst v := by
    intro env1 hph'
    unfold Fe.Sonatina.H.enter at hph'
    rw [hph] at hph'
    simp only [List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, harm, hev, hfit,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, ↓reduceIte, bindVals,
      List.length_singleton, beq_self_eq_true, List.zip_cons_cons, List.zip_nil_left,
      List.all_cons, List.all_nil, Bool.and_true, List.foldl_cons, List.foldl_nil,
      Option.some.injEq] at hph'
    exact hph'.symm
  cases hblks with
  | goto hb' hph' hbm ht hr =>
    rw [hb] at hb'; cases hb'
    rw [hstep _ hph'] at hbm
    exact ⟨_, hbm, .inl ⟨_, ht, hr⟩⟩
  | ret hb' hph' hbm ht =>
    rw [hb] at hb'; cases hb'
    rw [hstep _ hph'] at hbm
    exact ⟨_, hbm, .inr (.inl ⟨_, ht, rfl⟩)⟩
  | halt hb' hph' hbm ht =>
    rw [hb] at hb'; cases hb'
    rw [hstep _ hph'] at hbm
    exact ⟨_, hbm, .inr (.inr ⟨_, ht, rfl⟩)⟩
  | bodyHalt hb' hph' hbm =>
    rw [hb] at hb'; cases hb'
    rw [hstep _ hph'] at hbm
    exact ⟨_, hbm, rfl⟩

/-! ## Section 2: `CallData::len` (for 2-arg `decode_from<CallData>`) -/

/-- `<u256 as core::num::IntWord>::to_word`: identity on `u256` (`forward` in N, `return v0` in U). -/
def u256ToWordOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 1 [] && b.blocks.size == 1 &&
    match f.params, f.blocks.head?, b.blocks[0]? with
    | [(p0, .int 256)], some b0, some nb0 =>
      b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty && b1.body.isEmpty &&
          match b1.term, nb0.statements.toList, nb0.terminator with
          | .base (.ret [.var p0']), [⟨_, .define nOut (.forward fSrc)⟩], .return (some ro) =>
            p0' == p0 && nOut < b.values.size && fSrc.value == 0 && ro.value == nOut
          | _, _, _ => false
        | none => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

theorem u256ToWord_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : u256ToWordOk P S.module gU gN = true)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    o = .ret [.int 256 n] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int n) s w := by
  unfold u256ToWordOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
      obtain ⟨hsb, _, hrest⟩ := hok
      split at hrest; swap; · cases hrest
      rename_i p0 b0 nb0 hp hb0 hn0
      simp only [Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff, and_assoc] at hrest
      obtain ⟨hb0p, hb0b, _, hrest⟩ := hrest
      cases ht0 : b0.term with
      | base bt =>
        cases bt with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff, and_assoc] at hrest
            obtain ⟨hb1p, hb1b, hrest⟩ := hrest
            split at hrest; swap; · cases hrest
            rename_i p0' s0 nOut fSrc ro h1t hns0 hnt0
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hrest
            obtain ⟨rfl, hnOutLt, hfSrc, hro⟩ := hrest
            obtain ⟨env0, hp0, hblks0⟩ := execFunc_enter_1 hf hp hb0 hrun
            obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
            rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
            have hblks1 := hblocks_jump_next_ds ht0 hres0
            obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
            rw [hb1b] at hbm1; have h1eq := hbody_nil_eq hbm1; subst h1eq
            refine ⟨hblocks_ret_vals_ds h1t (by simp [evalOp, hp0]) hres1, ?_⟩
            have hnf := simpleBody_noFlags hsb
            have hent0 := simpleBody_entry hsb
            have hvalLe := simpleBody_valLe hsb
            have hent := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
              (v0 := .int n) (s := s) (w := w) hb hsb (fun _ _ hc => by simp at hc)
            let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
            have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
            have hSt0 : nb0.statements[0]? = some ⟨s0, .define nOut (.forward fSrc)⟩ := by
              rw [← Array.getElem?_toList, hns0]; rfl
            have hnst0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
              (fr := fr0) (blk := nb0) (rest := rest) (s := s) (w := w)
              ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0, rfl⟩
              (by rw [hfSrc]; simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
              (by rw [h0sz]; exact hnOutLt)
            let fr1 := (fr0.setVal nOut (.int n)).succ
            have hret : AtReturn fr1 (.int n) :=
              atReturn_some_ds hnf (by simp [fr1, fr0, frame0, hent0, hn0])
                (by rw [← Array.getElem?_toList, hns0]; rfl) hnt0 rfl
                (by simp [fr1, fr0, frame0]) (by simp [fr1, fr0, frame0])
                (by rw [hro]; exact succ_setVal_env_self (by rw [h0sz]; exact hnOutLt))
            exact ⟨fr0, s, w, fr1, hent, .single hnst0, hret⟩
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-- `<u64 as core::num::IntWord>::from_word`: `trunc v0 i64` / `bitcast<u256, u64>`. -/
def u64FromWordOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 1 [] && b.blocks.size == 1 &&
    match f.params, f.blocks.head?, b.blocks[0]? with
    | [(p0, .int 256)], some b0, some nb0 =>
      b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term, nb0.statements.toList, nb0.terminator with
          | [⟨[(vOut, .int 64)], .base (.cast .trunc (.var p0') (.int 64))⟩],
            .base (.ret [.var vOut']),
            [⟨_, .define nOut (.call _ bcN argsB effsB)⟩],
            .return (some ro) =>
            p0' == p0 && vOut' == vOut && nOut < b.values.size && ro.value == nOut &&
            callArgsIs argsB effsB [0] &&
            match P.funcs[bcN]? with
            | some fn => match fn.kind with
              | .intrinsic .bitcast ps res _ =>
                match ps.toList with
                | [pty] => P.types[pty]?.isSome && isIntTy P (unwrapViewTy P pty) 256 false && isIntTy P res 64 false
                | _ => false
              | _ => false
            | none => false
          | _, _, _, _ => false
        | none => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

theorem u64FromWord_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : u64FromWordOk P S.module gU gN = true) (hn : n < 2 ^ 64)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    o = .ret [.int 64 n] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int n) s w := by
  unfold u64FromWordOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 b0 nb0
      simp only [Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff] at hrest
      obtain ⟨⟨⟨hb0p, hb0b⟩, _⟩, hrest⟩ := hrest
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            rename_i vOut p0' vOut' s0 nOut sp0 bcN argsB effsB ro h1b h1t hns0 hnt0
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hb1s
            obtain ⟨rfl, rfl, hnOutLt, hro, haB, hbc⟩ := hb1s
            cases hfn : P.funcs[bcN]? with
            | none => rw [hfn] at hbc; cases hbc
            | some fn =>
              rw [hfn] at hbc; dsimp only at hbc
              cases hfk : fn.kind with
              | body _ _ _ _ _ => rw [hfk] at hbc; cases hbc
              | intrinsic ik ps res tyArgs =>
                rw [hfk] at hbc
                cases ik <;> try (simp at hbc; done)
                dsimp only at hbc
                obtain ⟨pty, hptySome, hptyInt, hresInt, hpsEq⟩ :
                    ∃ pty, P.types[pty]?.isSome = true ∧ isIntTy P (unwrapViewTy P pty) 256 false = true ∧
                      isIntTy P res 64 false = true ∧ ps = #[pty] := by
                  cases hpsL : ps.toList with
                  | nil => rw [hpsL] at hbc; cases hbc
                  | cons pty tl =>
                    cases tl with
                    | cons _ _ => rw [hpsL] at hbc; cases hbc
                    | nil =>
                      rw [hpsL] at hbc; simp only [Bool.and_eq_true] at hbc
                      exact ⟨pty, hbc.1.1, hbc.1.2, hbc.2, Array.toList_inj.mp (by simpa using hpsL)⟩
                subst hpsEq
                -- U
                obtain ⟨env0, hp0, hblks0⟩ := execFunc_enter_1 hf hp hb0 hrun
                obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
                rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
                have hblks1 := hblocks_jump_next_ds ht0 hres0
                obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                rw [h1b] at hbm1
                have hnMod64 : ((n : Int) % (2 ^ 64 : Int)).toNat = n := by omega
                obtain ⟨env1, hbv1, hbm1_1⟩ := hbody_step_ok_ds hbm1 (by
                  simp only [stepInst, evalOp, hp0, Fe.Sonatina.H.castVal, Fe.Sonatina.H.Ty.value,
                    Fe.Sonatina.CastOp.eval, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
                    Fe.Sonatina.H.Val.isScalar,
                    Fe.Sonatina.Ty.bits, Fe.Sonatina.H.widths, Fe.Sonatina.wrap,
                    ↓reduceIte, hnMod64]; rfl)
                have he1 := bindVals_one_eq hbv1; subst he1
                have h1eq := hbody_nil_eq hbm1_1; subst h1eq
                refine ⟨hblocks_ret_vals_ds h1t (by simp [evalOp]) hres1, ?_⟩
                -- N
                have hnf := simpleBody_noFlags hsb
                have hent0 := simpleBody_entry hsb
                have hvalLe := simpleBody_valLe hsb
                have hent := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
                  (v0 := .int n) (s := s) (w := w) hb hsb (fun _ _ hc => by simp at hc)
                let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
                have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
                obtain ⟨heB, hmaB⟩ := mapM_args_1_ds (fr := fr0) haB
                  (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                subst heB
                have hsc := scalarArgs_single_nonref (P := P) (host := specHost regionLen creations)
                  (keepViews := false) (p0 := pty) (v0 := .int n) hptySome (fun _ h => by cases h)
                have hcast : (castValue P (P.types.size + 1) (unwrapViewTy P pty) res (.int n) : InterpM Env World Value) = pure (.int n) := by
                  apply Fold.castP_eq
                  unfold isIntTy at hptyInt hresInt
                  cases hi1 : P.types[unwrapViewTy P pty]? with
                  | none => simp [hi1] at hptyInt
                  | some ti1 =>
                    cases hi2 : P.types[res]? with
                    | none => simp [hi2] at hresInt
                    | some ti2 =>
                      simp only [hi1, beq_iff_eq] at hptyInt
                      simp only [hi2, beq_iff_eq] at hresInt
                      have hof : oneField ti1 = none := by unfold oneField fieldTys; rw [hptyInt]; rfl
                      have hwrap : ({ bits := 64, signed := false } : Fe.Sem.IntTy).wrap (n : Int) = (n : Int) := by
                        simp only [Fe.Sem.IntTy.wrap, Fe.Sem.IntTy.ofPattern, Fe.Sem.IntTy.pattern,
                          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        have hmod : (n : Int) % (2 ^ 64 : Nat) = (n : Int) :=
                          Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hn)
                        rw [hmod]
                        simp only [Int.toNat_natCast, Nat.mod_eq_of_lt hn]
                      simp only [Fold.castP, Fold.castWrapP, Option.bind_eq_bind, hi1, hi2,
                        Option.bind_some, hof, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                        hptyInt, hresInt, hwrap]
                have hSt0 : nb0.statements[0]? = some ⟨s0, .define nOut (.call sp0 bcN argsB #[])⟩ := by
                  rw [← Array.getElem?_toList, hns0]; rfl
                have hnst0 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w
                    ⟨(fr0.setVal nOut (.int n)).succ :: rest⟩ s w := by
                  unfold StepTo; rw [step_atStmt P _ ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0, rfl⟩]
                  simp only [execStatement, statementWork, hfn, expectSome_some, pure_bind, hfk, hmaB]
                  have hintr : (intrinsic P (specHost regionLen creations) .bitcast #[pty] res tyArgs #[.int n] :
                      InterpM Env World Value) = pure (.int n) := by
                    unfold intrinsic
                    simp only [show (#[pty].size != (#[Value.int n] : Array Value).size) = false from rfl,
                      Bool.false_eq_true, ↓reduceIte, pure_bind, hsc,
                      show (#[unwrapViewTy P pty][0]? <|> some res) = some (unwrapViewTy P pty) from rfl,
                      show (#[Value.int n] : Array Value)[0]? = some (.int n) from rfl,
                      expectSome_some, hcast]
                  rw [hintr]
                  simp only [pure_bind, define_eq (by rw [h0sz]; exact hnOutLt),
                    next_eq (fr := fr0.setVal nOut (.int n)) hnf (by simp [fr0, frame0, hent0, hn0]) hSt0]
                  rfl
                let fr1 := (fr0.setVal nOut (.int n)).succ
                have hret : AtReturn fr1 (.int n) :=
                  atReturn_some_ds hnf (by simp [fr1, fr0, frame0, hent0, hn0])
                    (by rw [← Array.getElem?_toList, hns0]; rfl) hnt0 rfl
                    (by simp [fr1, fr0, frame0]) (by simp [fr1, fr0, frame0])
                    (by rw [hro]; exact succ_setVal_env_self (by rw [h0sz]; exact hnOutLt))
                exact ⟨fr0, s, w, fr1, hent, .single hnst0, hret⟩
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-- `<u256 as core::num::IntDowncast<u64>>::downcast_truncate`. -/
def downcastTruncateU64Ok (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 1 [] && b.blocks.size == 4 &&
    match f.params, f.blocks.head?, b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
    | [(p0, .int 256)], some b0, some nb0, some nb2, some nb3 =>
      b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty && nb2.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(vW, .int 256)], .base (.call gToWU [.var p0'])⟩], .base (.br (.imm 1 0) _ bid3) =>
            p0' == p0 &&
            match f.block? bid3 with
            | some b3 =>
              b3.phis.isEmpty &&
              match b3.body, b3.term with
              | [⟨[(vAnd, .int 256)], .base (.bin .and (.var vW') (.imm 256 cMask))⟩,
                 ⟨[(v64, .int 64)], .base (.call gFrWU [.var vAnd'])⟩],
                .base (.jump bid4) =>
                vW' == vW && cMask == 2 ^ 64 - 1 && vAnd' == vAnd &&
                match f.block? bid4 with
                | some b4 =>
                  match b4.phis, b4.body, b4.term with
                  | [⟨vPhi, .int 64, arms⟩], [], .base (.ret [.var vPhi']) =>
                    vPhi' == vPhi &&
                    (match arms.find? (fun a => a.2 == bid3) with
                     | some (.var vA, _) => vA == v64
                     | _ => false) &&
                    (match nb0.statements.toList, nb0.terminator with
                     | [⟨_, .define nW0 (.call _ gToWN aToW eToW)⟩,
                        ⟨_, .define nW (.forward fW)⟩,
                        ⟨_, .define nF (.const cF)⟩],
                       .branch cBr _ eBr =>
                       nW0 < b.values.size && nW < b.values.size && nF < b.values.size &&
                       nF != nW && u256ToWordOk P U gToWU gToWN && callArgsIs aToW eToW [0] &&
                       fW.value == nW0 && sconstBoolIs P cF false && cBr.value == nF &&
                       eBr.block == 2 && eBr.args.isEmpty &&
                       (match nb2.statements.toList, nb2.terminator, nb3.params.toList, nb3.statements.toList, nb3.terminator with
                        | [⟨_, .define nMsk (.const cMsk)⟩,
                           ⟨_, .define nAnd (.binary .bitAnd lA rA)⟩,
                           ⟨_, .define n64 (.call _ gFrWN aFrW eFrW)⟩,
                           ⟨_, .define nRes (.forward fRes)⟩],
                          .goto t3, [np], [], .return (some ro) =>
                          nMsk < b.values.size && nAnd < b.values.size && n64 < b.values.size &&
                          nRes < b.values.size && np < b.values.size && nMsk != nW &&
                          sconstIntIs P cMsk (2 ^ 64 - 1) && lA.value == nW && rA.value == nMsk &&
                          isU256Val P b nW && u64FromWordOk P U gFrWU gFrWN && callArgsIs aFrW eFrW [nAnd] &&
                          fRes.value == n64 && t3.block == 3 &&
                          (match t3.args.toList with | [ta0] => ta0.value == nRes | _ => false) &&
                          ro.value == np
                        | _, _, _, _, _ => false)
                     | _, _ => false)
                  | _, _, _ => false
                | none => false
              | _, _ => false
            | none => false
          | _, _ => false
        | none => false
      | _ => false
    | _, _, _, _, _ => false
  | _, _ => false

theorem downcastTruncateU64_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : downcastTruncateU64Ok P S.module gU gN = true) (hn : n < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    o = .ret [.int 64 (n % 2 ^ 64)] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int (n % 2 ^ 64)) s w := by
  have hmaskEq : n &&& (2 ^ 64 - 1) = n % 2 ^ 64 := Nat.and_two_pow_sub_one_eq_mod n 64
  have hmodLt : n % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  unfold downcastTruncateU64Ok at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest; generalize hn2 : b.blocks[2]? = mnb2 at hrest; generalize hn3 : b.blocks[3]? = mnb3 at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 b0 nb0 nb2 nb3
      simp only [Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff] at hrest
      obtain ⟨⟨⟨⟨hb0p, hb0b⟩, _⟩, hp2⟩, hrest⟩ := hrest
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            rename_i vW gToWU p0' _ bid3 h1b h1t
            simp only [Bool.and_eq_true, beq_iff_eq] at hb1s
            obtain ⟨rfl, hrest3⟩ := hb1s
            cases hb3 : f.block? bid3 with
            | none => rw [hb3] at hrest3; cases hrest3
            | some b3 =>
              rw [hb3] at hrest3; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest3
              obtain ⟨hb3p, hb3s⟩ := hrest3
              split at hb3s; swap; · cases hb3s
              rename_i vAnd vW' cMask v64 gFrWU vAnd' bid4 h3b h3t
              simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hb3s
              obtain ⟨rfl, rfl, rfl, hrest4⟩ := hb3s
              cases hb4 : f.block? bid4 with
              | none => rw [hb4] at hrest4; cases hrest4
              | some b4 =>
                rw [hb4] at hrest4; dsimp only at hrest4
                split at hrest4; swap; · cases hrest4
                rename_i vPhi arms vPhi' h4p h4b h4t
                simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hrest4
                obtain ⟨rfl, harmOk, hnb0⟩ := hrest4
                cases harm : arms.find? (fun a => a.2 == bid3) with
                | none => rw [harm] at harmOk; cases harmOk
                | some armPair =>
                  rw [harm] at harmOk
                  cases armPair with
                  | mk aop aprev =>
                    cases aop with
                    | imm _ _ => cases harmOk
                    | var vA =>
                      simp only [beq_iff_eq] at harmOk; subst harmOk
                      have haprev : aprev = bid3 := beq_iff_eq.mp (by simpa using List.find?_some harm)
                      subst haprev
                      split at hnb0; swap; · cases hnb0
                      rename_i s0 nW0 sp0 gToWN aToW eToW s1 nW fW s2 nF cF cBr _ eBr hns0 hnt0
                      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb0
                      obtain ⟨hnW0Lt, hnWLt, hnFLt, hnFW, htoWOk, haToW, hfW, hcF, hcBr, heBrB, heBrA, hnb2⟩ := hnb0
                      split at hnb2; swap; · cases hnb2
                      rename_i s20 nMsk cMsk s21 nAnd lA rA s22 n64 sp22 gFrWN aFrW eFrW s23 nRes fRes t3 np ro hns2 hnt2 hnp3 hns3 hnt3
                      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, and_assoc] at hnb2
                      obtain ⟨hnMskLt, hnAndLt, hn64Lt, hnResLt, hnpLt, hnMskW, hcMsk, hlA, hrA, htyW,
                          hfrWOk, haFrW, hfRes, ht3B, ht3A, hro⟩ := hnb2
                      -- U execution
                      obtain ⟨env0, hp0, hblks0⟩ := execFunc_enter_1 hf hp hb0 hrun
                      obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
                      rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
                      have hblks1 := hblocks_jump_next_ds ht0 hres0
                      obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                      rw [h1b] at hbm1
                      obtain ⟨oTW, hctw, hcontTW⟩ := hbody_call_out_ds (vs := [.int 256 n]) hbm1 (by simp [evalOp, hp0])
                      -- N entry
                      have hnf := simpleBody_noFlags hsb
                      have hent0 := simpleBody_entry hsb
                      have hvalLe := simpleBody_valLe hsb
                      have hent := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
                        (v0 := .int n) (s := s) (w := w) hb hsb (fun _ _ hc => by simp at hc)
                      let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
                      have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
                      have hSt0 : ∀ (k : Nat) st_k, (([⟨s0, .define nW0 (.call sp0 gToWN aToW eToW)⟩,
                          ⟨s1, .define nW (.forward fW)⟩, ⟨s2, .define nF (.const cF)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb0.statements[k]? = some st_k := by
                        intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
                      obtain ⟨heTW, hmaTW⟩ := mapM_args_1_ds (fr := fr0) haToW
                        (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                      subst heTW
                      have htoWBody : (nBodyOf P gToWN).isSome = true := by
                        unfold u256ToWordOk at htoWOk
                        cases hbw : bodyOf P gToWN with | none => cases hfu : S.module.func? gToWU <;> simp [hbw, hfu] at htoWOk | some _ => exact bodyOf_nBodyOf_isSome hbw
                      obtain ⟨hctwU, hctwN⟩ := u256ToWord_sound (regionLen := regionLen) (creations := creations)
                        (rest := { fr0 with work := [], pending := some ⟨.define nW0, #[]⟩ } :: rest)
                        (s := s) (w := w) htoWOk hctw
                      subst hctwU
                      obtain ⟨env1, hbv1, hbm1_1⟩ := hcontTW
                      have he1 := bindVals_one_eq hbv1; subst he1
                      have h1eq := hbody_nil_eq hbm1_1; subst h1eq
                      have hblks3 := hblocks_br_next_ds (cond := false) h1t (by simp [evalOp]) hres1
                      simp only [Bool.false_eq_true, ↓reduceIte] at hblks3
                      obtain ⟨bo3, hbm3, hres3⟩ := hblocks_step_body hb3 hb3p hblks3
                      rw [h3b] at hbm3
                      obtain ⟨env2, hbv2, hbm3_1⟩ := hbody_step_ok_ds hbm3 (by
                        rw [stepInst_and_u256 (a := n) (b := 2 ^ 64 - 1) (by simp [evalOp]) (by simp [evalOp]), hmaskEq])
                      have he2 := bindVals_one_eq hbv2; subst he2
                      obtain ⟨oFW, hcfw, hcontFW⟩ := hbody_call_out_ds (vs := [.int 256 (n % 2 ^ 64)]) hbm3_1 (by simp [evalOp])
                      -- N steps in nb0 -> nb2
                      have hnst0 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                        ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩
                        hmaTW htoWBody (by rw [h0sz]; exact hnW0Lt) (by simp [fr0, frame0]) hctwN
                      let fr1 := (fr0.setVal nW0 (.int n)).succ
                      have hnst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                        (fr := fr1) (blk := nb0) (rest := rest) (s := s) (w := w)
                        ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩
                        (by rw [hfW]; exact succ_setVal_env_self (by rw [h0sz]; exact hnW0Lt))
                        (by simp [fr1, h0sz, hnWLt])
                      let fr2 := (fr1.setVal nW (.int n)).succ
                      have hnst2 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                        (fr := fr2) (blk := nb0) (rest := rest) (s := s) (w := w)
                        ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩
                        (evalExpr_sconstBool hcF) (by simp [fr2, fr1, h0sz, hnFLt])
                      let fr3 := (fr2.setVal nF (.bool false)).succ
                      have hnbr0 := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                        (fr := fr3) (blk := nb0) (tgtBlk := nb2) (cond := false) (rest := rest) (s := s) (w := w)
                        hnf (by simp [fr3, fr2, fr1, fr0, frame0, hent0, hn0])
                        (by rw [← Array.getElem?_toList, hns0]; rfl) rfl
                        hnt0 (by rw [hcBr]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnFLt]))
                        (by simp [fr3, fr2, fr1, fr0, frame0, heBrB, hn2]) hp2 (by simp [heBrA])
                      simp only [Bool.false_eq_true, ↓reduceIte, heBrB] at hnbr0
                      let frB2 := fr3.jumpArgs 2 [] []
                      have hSt2 : ∀ (k : Nat) st_k, (([⟨s20, .define nMsk (.const cMsk)⟩, ⟨s21, .define nAnd (.binary .bitAnd lA rA)⟩,
                          ⟨s22, .define n64 (.call sp22 gFrWN aFrW eFrW)⟩, ⟨s23, .define nRes (.forward fRes)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb2.statements[k]? = some st_k := by
                        intro k st_k hk; rw [← Array.getElem?_toList, hns2]; exact hk
                      have hnst20 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                        (fr := frB2) (blk := nb2) (rest := rest) (s := s) (w := w)
                        ⟨hnf, by simp [frB2, fr3, fr2, fr1, fr0, frame0, hn2], hSt2 0 _ rfl, rfl⟩
                        (evalExpr_sconstInt (by decide) hcMsk) (by simp [frB2, fr3, fr2, fr1, h0sz, hnMskLt])
                      let frB2_1 := (frB2.setVal nMsk (.int (2 ^ 64 - 1))).succ
                      have hviW : isIntTy P (b.values[nW]!.ty) 256 false = true := by
                        obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec htyW
                        have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                        have hEq : b.values[nW]! = vi := by rw [getElem!_pos b.values nW hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                        rw [hEq]; simp [isIntTy, hty, hti]
                      have hnst21 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                        (fr := frB2_1) (blk := nb2) (rest := rest) (s := s) (w := w)
                        ⟨hnf, by simp [frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, hn2], hSt2 1 _ rfl, rfl⟩
                        (by rw [hlA]; simp only [frB2_1, succ_setVal_env_ne hnMskW.symm, frB2, jumpArgs_nil_env, fr3, succ_setVal_env_ne hnFW.symm]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnWLt]))
                        (by rw [hrA]; exact succ_setVal_env_self (by simp [frB2, fr3, fr2, fr1, h0sz, hnMskLt]))
                        (by rw [hlA]; exact htyW)
                        (by rw [hlA]; exact binaryValue_u256_bitAnd hviW hn (by decide))
                        (by simp [frB2_1, frB2, fr3, fr2, fr1, h0sz, hnAndLt])
                      rw [hmaskEq] at hnst21
                      let frB2_2 := (frB2_1.setVal nAnd (.int (n % 2 ^ 64))).succ
                      obtain ⟨heFW, hmaFW⟩ := mapM_args_1_ds (fr := frB2_2) haFrW
                        (by exact succ_setVal_env_self (by simp [frB2_1, frB2, fr3, fr2, fr1, h0sz, hnAndLt]))
                      subst heFW
                      have hfrWBody : (nBodyOf P gFrWN).isSome = true := by
                        unfold u64FromWordOk at hfrWOk
                        cases hbf : bodyOf P gFrWN with | none => cases hfu : S.module.func? gFrWU <;> simp [hbf, hfu] at hfrWOk | some _ => exact bodyOf_nBodyOf_isSome hbf
                      obtain ⟨hcfwU, hcfwN⟩ := u64FromWord_sound (regionLen := regionLen) (creations := creations)
                        (rest := { frB2_2 with work := [], pending := some ⟨.define n64, #[]⟩ } :: rest)
                        (s := s) (w := w) hfrWOk hmodLt hcfw
                      subst hcfwU
                      obtain ⟨env3, hbv3, hbm3_2⟩ := hcontFW
                      have he3 := bindVals_one_eq hbv3; subst he3
                      have h3eq := hbody_nil_eq hbm3_2; subst h3eq
                      have hblks4 := hblocks_jump_next_ds h3t hres3
                      obtain ⟨bo4, hbm4, hres4⟩ := hblocks_phi1_next (v := .int 64 (n % 2 ^ 64)) hb4 h4p harm (by simp [evalOp])
                        (by simp only [Fe.Sonatina.H.Val.fitsIn, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; exact hmodLt) hblks4
                      rw [h4b] at hbm4; have h4eq := hbody_nil_eq hbm4; subst h4eq
                      refine ⟨hblocks_ret_vals_ds h4t (by simp [evalOp]) hres4, ?_⟩
                      have hnst22 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                        ⟨hnf, by simp [frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, hn2], hSt2 2 _ rfl, rfl⟩
                        hmaFW hfrWBody (by simp [frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hn64Lt])
                        (by simp [frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0]) hcfwN
                      let frB2_3 := (frB2_2.setVal n64 (.int (n % 2 ^ 64))).succ
                      have hnst23 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                        (fr := frB2_3) (blk := nb2) (rest := rest) (s := s) (w := w)
                        ⟨hnf, by simp [frB2_3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, hn2], hSt2 3 _ rfl, rfl⟩
                        (by rw [hfRes]; exact succ_setVal_env_self (by simp [frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hn64Lt]))
                        (by simp [frB2_3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hnResLt])
                      let frB2_4 := (frB2_3.setVal nRes (.int (n % 2 ^ 64))).succ
                      cases ht3AL : t3.args.toList with
                      | nil => rw [ht3AL] at ht3A; cases ht3A
                      | cons ta0 r0 => cases r0 with
                        | cons _ _ => rw [ht3AL] at ht3A; cases ht3A
                        | nil =>
                          rw [ht3AL] at ht3A; simp only [beq_iff_eq] at ht3A
                          have ht3AEq : t3.args = #[ta0] := Array.toList_inj.mp (by simpa using ht3AL)
                          have hnp3Eq : nb3.params = #[np] := Array.toList_inj.mp (by simpa using hnp3)
                          have hngt3 := step_goto_one_arg (P := P) (host := specHost regionLen creations) (I := I)
                            (fr := frB2_4) (blk := nb2) (tgtBlk := nb3) (tgt := t3) (p0 := np) (a0 := ta0)
                            (val := .int (n % 2 ^ 64)) (rest := rest) (s := s) (w := w)
                            hnf (by simp [frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, hn2])
                            (by rw [← Array.getElem?_toList, hns2]; rfl) rfl
                            hnt2 (by rw [ht3B]; exact hn3) hnp3Eq ht3AEq
                            (by rw [ht3A]; exact succ_setVal_env_self (by simp [frB2_3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hnResLt]))
                            (by simp [frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hnpLt])
                          let frB3 := frB2_4.jumpArgs t3.block [np] [.int (n % 2 ^ 64)]
                          have hret : AtReturn frB3 (.int (n % 2 ^ 64)) :=
                            atReturn_some_ds hnf (by simp [frB3, ht3B, frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, hn3])
                              (by rw [← Array.getElem?_toList, hns3]; rfl) hnt3 rfl
                              (by simp [frB3, frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0])
                              (by simp [frB3, frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0])
                              (by rw [hro]; simp only [frB3, jumpArgs_one_env]; exact setVal_env_self (by simp [frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hnpLt]))
                          exact ⟨fr0, s, w, frB3, hent,
                            hnst0.trans ((Steps.single hnst1).trans ((Steps.single hnst2).trans
                              ((Steps.single hnbr0).trans ((Steps.single hnst20).trans ((Steps.single hnst21).trans
                                (hnst22.trans ((Steps.single hnst23).trans (.single hngt3)))))))), hret⟩
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-- `<std::evm::calldata::CallData as core::abi::ByteSource>::size`. -/
def callDataSizeOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 1 [0] && b.blocks.size == 4 &&
    match f.params, f.blocks.head?, b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[3]? with
    | [(p0, t0)], some b0, some nb0, some nb1, some nb2, some nb3 =>
      isSingleI256Struct U t0 && b0.phis.isEmpty && b0.body.isEmpty &&
      nb0.params.isEmpty && nb1.params.isEmpty && nb2.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(vCsz, .int 256)], .base (.evm .calldataSize [])⟩,
             ⟨[(vB1, .int 256)], .extractConst (.var p0a) 0⟩,
             ⟨[(vGt, .int 1)], .base (.cmp .gt (.var vB1') (.var vCsz1))⟩],
            .base (.br (.var vGt') bid2 bid3) =>
            p0a == p0 && [p0, vCsz, vB1, vGt].Nodup && vB1' == vB1 && vCsz1 == vCsz && vGt' == vGt &&
            match f.block? bid2, f.block? bid3 with
            | some b2, some b3 =>
              b2.phis.isEmpty && b2.body.isEmpty && b3.phis.isEmpty &&
              match b2.term, b3.body, b3.term with
              | .base (.jump bid4),
                [⟨[(vB2, .int 256)], .extractConst (.var p0b) 0⟩,
                 ⟨[(vDiff, .int 256), (vOvf, .int 1)], .base (.ovf .usubo (.var vCsz2) (.var vB2'))⟩],
                .base (.br (.var vOvf') _ bid6) =>
                p0b == p0 && vB2 != vCsz && vB2' == vB2 && vCsz2 == vCsz && vOvf != vDiff && vOvf' == vOvf &&
                match f.block? bid6, f.block? bid4 with
                | some b6, some b4 =>
                  b6.phis.isEmpty &&
                  match b6.body, b6.term, b4.phis, b4.body, b4.term with
                  | [⟨[(vDt, .int 64)], .base (.call gDtU [.var vDiff'])⟩], .base (.jump bid4b),
                    [⟨vPhi, .int 64, arms⟩], [], .base (.ret [.var vPhi']) =>
                    vDiff' == vDiff && bid4b == bid4 && vPhi' == vPhi &&
                    (match arms.find? (fun a => a.2 == bid2) with | some (.imm b2 v2, _) => b2 == 64 && v2 == 0 | _ => false) &&
                    (match arms.find? (fun a => a.2 == bid6) with | some (.var vA, _) => vA == vDt | _ => false) &&
                    (match nb0.statements.toList, nb0.terminator with
                     | [⟨_, .define nCs0 (.call _ cdsN aCs eCs)⟩,
                        ⟨_, .define nCs (.forward fCs)⟩,
                        ⟨_, .define nB1 (.load pl1 _)⟩,
                        ⟨_, .define nGt (.binary (.comp .gt) lG rG)⟩],
                       .branch cG tG eG =>
                       nCs0 < b.values.size && nCs < b.values.size && nB1 < b.values.size && nGt < b.values.size &&
                       [0, nCs0, nCs, nB1, nGt].Nodup &&
                       aCs.isEmpty && eCs.isEmpty &&
                       builtinIs P cdsN .CallDataSize (fun ps => ps.isEmpty) &&
                       (match P.funcs[cdsN]? with
                        | some fn => match fn.kind with | .intrinsic _ _ res _ => isIntTy P res 256 false | _ => false
                        | none => false) &&
                       fCs.value == nCs0 && hasCapFieldDS P b 0 0 &&
                       pl1.base == .capabilityTarget 0 && projFieldIs pl1.path 0 &&
                       lG.value == nB1 && rG.value == nCs && isU256Val P b nB1 &&
                       cG.value == nGt && tG.block == 1 && tG.args.isEmpty && eG.block == 2 && eG.args.isEmpty &&
                       (match nb1.statements.toList, nb1.terminator, nb2.statements.toList, nb2.terminator,
                              nb3.params.toList, nb3.statements.toList, nb3.terminator with
                        | [⟨_, .define n0 (.const c0)⟩, ⟨_, .define n0f (.forward f0)⟩], .goto t1,
                          [⟨_, .define nB2 (.load pl2 _)⟩,
                           ⟨_, .define nDiff (.binary (.sub .checked) lD rD)⟩,
                           ⟨_, .define nDt (.call _ gDtN aDt eDt)⟩,
                           ⟨_, .define nDtf (.forward fDt)⟩], .goto t2,
                          [np], [], .return (some ro) =>
                          n0 < b.values.size && n0f < b.values.size && nB2 < b.values.size &&
                          nDiff < b.values.size && nDt < b.values.size && nDtf < b.values.size &&
                          np < b.values.size && nB2 != nCs &&
                          (match c0 with
                           | .value (.int ty lit) | .ref _ _ (some (.int ty lit)) => isIntTy P ty 64 false && lit.val == 0
                           | _ => false) &&
                          f0.value == n0 && t1.block == 3 &&
                          (match t1.args.toList with | [a] => a.value == n0f | _ => false) &&
                          pl2.base == .capabilityTarget 0 && projFieldIs pl2.path 0 &&
                          lD.value == nCs && rD.value == nB2 && isU256Val P b nCs &&
                          downcastTruncateU64Ok P U gDtU gDtN && callArgsIs aDt eDt [nDiff] &&
                          fDt.value == nDt && t2.block == 3 &&
                          (match t2.args.toList with | [a] => a.value == nDtf | _ => false) &&
                          ro.value == np
                        | _, _, _, _, _, _, _ => false)
                     | _, _ => false)
                  | _, _, _, _, _ => false
                | _, _ => false
              | _, _, _ => false
            | _, _ => false
          | _, _ => false
        | none => false
      | _ => false
    | _, _, _, _, _, _ => false
  | _, _ => false

theorem callDataSize_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {c : Nat} {path : List CellStep} {x : Value}
    {base : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : callDataSizeOk P S.module gU gN = true)
    (hwrel : WorldRel w st)
    (hc : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg #[.int base]))
    (hbase : base < 2 ^ 256)
    (hrun : ExecFunc S I gU [.agg [.int 256 base]] st o) :
    ∃ (sz64 : Nat), sz64 < 2 ^ 64 ∧
      o = .ret [.int 64 sz64] st ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c path)] #[] rest s w (.int sz64) s w := by
  unfold callDataSizeOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest; generalize hn1 : b.blocks[1]? = mnb1 at hrest; generalize hn2 : b.blocks[2]? = mnb2 at hrest; generalize hn3 : b.blocks[3]? = mnb3 at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 t0 b0 nb0 nb1 nb2 nb3
      simp only [Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff, and_assoc] at hrest
      obtain ⟨_, hb0p, hb0b, _, hp1, hp2, hrest⟩ := hrest
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            rename_i vCsz vB1 p0a vGt vB1' vCsz1 vGt' bid2 bid3 h1b h1t
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hb1s
            obtain ⟨rfl, hndU, rfl, rfl, rfl, hrest23⟩ := hb1s
            simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hndU
            cases hb2 : f.block? bid2 with
            | none => rw [hb2] at hrest23; cases hrest23
            | some b2 =>
              cases hb3 : f.block? bid3 with
              | none => rw [hb2, hb3] at hrest23; cases hrest23
              | some b3 =>
                rw [hb2, hb3] at hrest23; simp only [Bool.and_eq_true, List.isEmpty_iff, and_assoc] at hrest23
                obtain ⟨hb2p, hb2b, hb3p, hrest3⟩ := hrest23
                split at hrest3; swap; · cases hrest3
                rename_i bid4 vB2 p0b vDiff vOvf vCsz2 vB2' vOvf' _ bid6 h2t h3b h3t
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hrest3
                obtain ⟨rfl, hvB2C, rfl, rfl, hvOD, rfl, hrest64⟩ := hrest3
                cases hb6 : f.block? bid6 with
                | none => rw [hb6] at hrest64; cases hrest64
                | some b6 =>
                  cases hb4 : f.block? bid4 with
                  | none => rw [hb6, hb4] at hrest64; cases hrest64
                  | some b4 =>
                    rw [hb6, hb4] at hrest64; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest64
                    obtain ⟨hb6p, hrest6⟩ := hrest64
                    split at hrest6; swap; · cases hrest6
                    rename_i vDt gDtU vDiff' bid4b vPhi arms vPhi' h6b h6t h4p h4b h4t
                    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hrest6
                    obtain ⟨rfl, rfl, rfl, harm2Ok, harm6Ok, hnb0⟩ := hrest6
                    cases harm2 : arms.find? (fun a => a.2 == bid2) with
                    | none => rw [harm2] at harm2Ok; cases harm2Ok
                    | some ap2 =>
                      rw [harm2] at harm2Ok
                      cases ap2 with | mk aop2 ap2b =>
                      cases aop2 with | var _ => cases harm2Ok | imm bits2 val2 =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at harm2Ok
                      obtain ⟨rfl, rfl⟩ := harm2Ok
                      have hap2b : ap2b = bid2 := beq_iff_eq.mp (by simpa using List.find?_some harm2)
                      subst hap2b
                      cases harm6 : arms.find? (fun a => a.2 == bid6) with
                      | none => rw [harm6] at harm6Ok; cases harm6Ok
                      | some ap6 =>
                        rw [harm6] at harm6Ok
                        cases ap6 with | mk aop6 ap6b =>
                        cases aop6 with | imm _ _ => cases harm6Ok | var vA6 =>
                        simp only [beq_iff_eq] at harm6Ok; subst harm6Ok
                        have hap6b : ap6b = bid6 := beq_iff_eq.mp (by simpa using List.find?_some harm6)
                        subst hap6b
                        split at hnb0; swap; · cases hnb0
                        rename_i s0 nCs0 sp0 cdsN aCs eCs s1 nCs fCs s2 nB1 pl1 md1 s3 nGt lG rG cG tG eG hns0 hnt0
                        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff, and_assoc] at hnb0
                        obtain ⟨hnCs0Lt, hnCsLt, hnB1Lt, hnGtLt, hndN, haCsE, heCsE, hbi, hresInt,
                            hfCs, hcap0, hpl1B, hpl1P, hlG, hrG, htyB1, hcG, htGB, htGA, heGB, heGA, hnb123⟩ := hnb0
                        subst haCsE; subst heCsE
                        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hndN
                        split at hnb123; swap; · cases hnb123
                        rename_i s10 n0 c0 s11 n0f f0 t1 s20 nB2 pl2 md2 s21 nDiff lD rD s22 nDt sp22 gDtN aDt eDt
                            s23 nDtf fDt t2 np ro hns1 hnt1 hns2 hnt2 hnp3 hns3 hnt3
                        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, and_assoc] at hnb123
                        obtain ⟨hn0Lt, hn0fLt, hnB2Lt, hnDiffLt, hnDtLt, hnDtfLt, hnpLt, hnB2Cs, hc0, hf0,
                            ht1B, ht1A, hpl2B, hpl2P, hlD, hrD, htyCs, hdtOk, haDt, hfDt, ht2B, ht2A, hro⟩ := hnb123
                        -- U: b0 -> b1 (calldataSize, extract base)
                        obtain ⟨env0, hp0, hblks0⟩ := execFunc_enter_1 hf hp hb0 hrun
                        obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
                        rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
                        have hblks1 := hblocks_jump_next_ds ht0 hres0
                        obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                        rw [h1b] at hbm1
                        obtain ⟨uCsz, hstepCsz, hspecCsz⟩ := stepInst_ctx_noGas (c := S.ctx) (I := I) (env := env0) (st := st)
                          (name := .CallDataSize) (cf := .callDataSize) (eop := .calldataSize) rfl (by decide)
                        obtain ⟨env1, hbv1, hbm1_1⟩ := hbody_step_ok_ds hbm1 hstepCsz
                        have he1 := bindVals_one_eq hbv1; subst he1
                        obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1 (by
                          simp [stepInst, evalOp, insert_ne (Ne.symm hndU.1.1), hp0]; exact ⟨rfl, rfl⟩)
                        have he2 := bindVals_one_eq hbv2; subst he2
                        let csz := uCsz.toNat
                        have hcszLt : csz < 2 ^ 256 := uCsz.val.isLt
                        -- N: enter -> CallDataSize -> fwd -> load base -> gt
                        have hnf := simpleBody_noFlags hsb
                        have hent0 := simpleBody_entry hsb
                        have hvalLe := simpleBody_valLe hsb
                        have hpl1PEq := projFieldIs_eq hpl1P
                        have hpl2PEq := projFieldIs_eq hpl2P
                        have hent := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
                          (v0 := .ref (.cell c path)) (s := s) (w := w) hb hsb
                          (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
                        let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c path))
                        have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
                        have hSt0 : ∀ (k : Nat) st_k, ([⟨s0, .define nCs0 (.call sp0 cdsN #[] #[])⟩, ⟨s1, .define nCs (.forward fCs)⟩,
                            ⟨s2, .define nB1 (.load pl1 md1)⟩, ⟨s3, .define nGt (.binary (.comp .gt) lG rG)⟩][k]? = some st_k) → nb0.statements[k]? = some st_k := by
                          intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
                        obtain ⟨fn, ps, res, tyArgs, hfn, hfk, hpsE⟩ := builtinIs_spec hbi
                        rw [hfn] at hresInt; dsimp only at hresInt; rw [hfk] at hresInt; dsimp only at hresInt
                        have hpsNil : ps = #[] := Array.isEmpty_iff.mp hpsE
                        subst hpsNil
                        have hresTy : intTy? P res = some (.mk 256 false) := by
                          unfold isIntTy at hresInt; unfold intTy?
                          cases h1 : P.types[res]? with
                          | none => simp [h1] at hresInt
                          | some ti => cases ti; rw [h1] at hresInt; simp only [beq_iff_eq] at hresInt; subst hresInt; rfl
                        have hsc0 : (scalarArgs P (specHost regionLen creations) false #[] #[] :
                            InterpM Env World (Array TypeId × Array Value)) = pure (#[], #[]) := by
                          have hsp : Fold.scalarArgsP P #[] #[] = some (#[], #[]) := by simp [Fold.scalarArgsP]
                          exact Fold.scalarArgsP_eq _ false hsp
                        have hhintCsz : ((intrinsic P (specHost regionLen creations) (.builtin .CallDataSize) #[] res tyArgs #[]).run s).run.exec I w =
                            some (.ok (.ok (.int csz, s), w)) := by
                          have hictx := intrinsic_ctx (host := specHost regionLen creations) (P := P) (eop := .calldataSize)
                            (cf := .callDataSize) (name := .CallDataSize) (res := res) (tyArgs := tyArgs) rfl hresTy
                          rw [hictx]
                          have hcw := hspecCsz (regionLen := regionLen) (creations := creations) hwrel
                          simp only [go_liftHost, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
                            hcw, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
                            Fe.Sem.IntTy.ofPattern, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                            Nat.mod_eq_of_lt hcszLt, csz]
                        have hnst0 := step_call_builtin_define (P := P) (host := specHost regionLen creations) (I := I)
                          (fr := fr0) (blk := nb0) (rest := rest) (s := s) (w := w)
                          ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩
                          (by simp) hfn hfk ⟨by decide, by decide, by decide, by decide, by decide⟩ hsc0 hhintCsz
                          (by rw [h0sz]; exact hnCs0Lt)
                        let fr1 := (fr0.setVal nCs0 (.int csz)).succ
                        have hnst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                          (fr := fr1) (blk := nb0) (rest := rest) (s := s) (w := w)
                          ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩
                          (by rw [hfCs]; exact succ_setVal_env_self (by rw [h0sz]; exact hnCs0Lt))
                          (by simp [fr1, h0sz, hnCsLt])
                        let fr2 := (fr1.setVal nCs (.int csz)).succ
                        have hnst2 := step_load_capField0 (host := specHost regionLen creations) (I := I)
                          (fr := fr2) (blk := nb0) (rest := rest) (s := s) (w := w)
                          ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩
                          (placeBase_capTarget_eq hpl1B) hpl1PEq (by
                            simp only [fr2, succ_setVal_env_ne hndN.1.2.1, fr1, succ_setVal_env_ne hndN.1.1]
                            simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega])
                          hcap0 hc hget rfl (by simp [fr2, fr1, h0sz, hnB1Lt])
                        let fr3 := (fr2.setVal nB1 (.int base)).succ
                        have hnst3 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
                          (fr := fr3) (blk := nb0) (rest := rest) (s := s) (w := w)
                          ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 3 _ rfl, rfl⟩
                          (by rw [hlG]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnB1Lt]))
                          (by rw [hrG]; simp only [fr3, succ_setVal_env_ne hndN.2.2.1.1]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnCsLt]))
                          (by rw [hlG]; exact htyB1) (by simp [fr3, fr2, fr1, h0sz, hnGtLt])
                        have hPre3 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨fr3 :: rest⟩ s w :=
                          (Steps.single hnst0).trans ((Steps.single hnst1).trans hnst2)
                        have hnp3Eq : nb3.params = #[np] := Array.toList_inj.mp (by simpa using hnp3)
                        by_cases hgt : base > csz
                        · -- base > csz -> return 0
                          obtain ⟨env3, hbv3, hbm1_3⟩ := hbody_step_ok_ds hbm1_2 (by
                            refine Eq.trans (stepInst_gt_u256 (a := base) (b := csz) (by simp only [evalOp, Std.TreeMap.getElem?_insert_self]) (by simp only [evalOp]; rw [insert_ne (Ne.symm hndU.2.1.1), Std.TreeMap.getElem?_insert_self])) (by simp only [hgt, ↓reduceIte]; rfl))
                          have he3 := bindVals_one_eq hbv3; subst he3
                          have h1eq := hbody_nil_eq hbm1_3; subst h1eq
                          have hblks2 := hblocks_br_next_ds (cond := true) h1t (by simp [evalOp]) hres1
                          simp only [↓reduceIte] at hblks2
                          obtain ⟨bo2, hbm2, hres2⟩ := hblocks_step_body hb2 hb2p hblks2
                          rw [hb2b] at hbm2; have h2eq := hbody_nil_eq hbm2; subst h2eq
                          have hblks4 := hblocks_jump_next_ds h2t hres2
                          obtain ⟨bo4, hbm4, hres4⟩ := hblocks_phi1_next (v := .int 64 0) hb4 h4p harm2 (by simp [evalOp])
                            (by simp [Fe.Sonatina.H.Val.fitsIn]) hblks4
                          rw [h4b] at hbm4; have h4eq := hbody_nil_eq hbm4; subst h4eq
                          refine ⟨0, by decide, hblocks_ret_vals_ds h4t (by simp [evalOp]) hres4, ?_⟩
                          have hcmpT : Fe.Sem.IntTy.compare .gt (base : Int) (csz : Int) = true := by
                            simp [Fe.Sem.IntTy.compare]; omega
                          rw [hcmpT] at hnst3
                          let fr4 := (fr3.setVal nGt (.bool true)).succ
                          have hnbr0 := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                            (fr := fr4) (blk := nb0) (tgtBlk := nb1) (cond := true) (rest := rest) (s := s) (w := w)
                            hnf (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0])
                            (by rw [← Array.getElem?_toList, hns0]; rfl) rfl
                            hnt0 (by rw [hcG]; exact succ_setVal_env_self (by simp [fr3, fr2, fr1, h0sz, hnGtLt]))
                            (by simp [fr4, fr3, fr2, fr1, fr0, frame0, htGB, hn1]) hp1 (by simp [htGA])
                          simp only [↓reduceIte, htGB] at hnbr0
                          let frB1 := fr4.jumpArgs 1 [] []
                          have hSt1 : ∀ (k : Nat) st_k, (([⟨s10, .define n0 (.const c0)⟩, ⟨s11, .define n0f (.forward f0)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb1.statements[k]? = some st_k := by
                            intro k st_k hk; rw [← Array.getElem?_toList, hns1]; exact hk
                          have hev0 : (evalExpr P (specHost regionLen creations) frB1 (.const c0) :
                              InterpM Env World (Value × Frame)) = pure (.int 0, frB1) := by
                            have hconstInt0 : ∀ (ty : TypeId) lit,
                                isIntTy P ty 64 false = true → lit.val = 0 →
                                (constValue P (specHost regionLen creations) (.int ty lit) : InterpM Env World Value) = pure (.int 0) := by
                              intro ty lit hty hlv
                              apply Fold.constP_eq
                              unfold isIntTy at hty
                              cases hi : P.types[ty]? with
                              | none => simp [hi] at hty
                              | some ti =>
                                cases ti; simp only [hi, beq_iff_eq] at hty; subst hty
                                simp [Fold.constP, intTy?, hi, hlv, Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max]
                            cases c0 with
                            | value cv =>
                              cases cv <;> try (simp at hc0; done)
                              rename_i ty lit
                              simp only [Bool.and_eq_true, beq_iff_eq] at hc0
                              simp only [evalExpr, hconstInt0 ty lit hc0.1 hc0.2, pure_bind]
                            | ref _ _ cv =>
                              cases cv with
                              | none => simp at hc0
                              | some cv' =>
                                cases cv' <;> try (simp at hc0; done)
                                rename_i ty lit
                                simp only [Bool.and_eq_true, beq_iff_eq] at hc0
                                simp only [evalExpr, hconstInt0 ty lit hc0.1 hc0.2, pure_bind]
                            | _ => simp at hc0
                          have hnst10 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                            (fr := frB1) (blk := nb1) (rest := rest) (s := s) (w := w)
                            ⟨hnf, by simp [frB1, fr4, fr3, fr2, fr1, fr0, frame0, hn1], hSt1 0 _ rfl, rfl⟩
                            hev0 (by simp [frB1, fr4, fr3, fr2, fr1, h0sz, hn0Lt])
                          let frB1_1 := (frB1.setVal n0 (.int 0)).succ
                          have hnst11 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                            (fr := frB1_1) (blk := nb1) (rest := rest) (s := s) (w := w)
                            ⟨hnf, by simp [frB1_1, frB1, fr4, fr3, fr2, fr1, fr0, frame0, hn1], hSt1 1 _ rfl, rfl⟩
                            (by rw [hf0]; exact succ_setVal_env_self (by simp [frB1, fr4, fr3, fr2, fr1, h0sz, hn0Lt]))
                            (by simp [frB1_1, frB1, fr4, fr3, fr2, fr1, h0sz, hn0fLt])
                          let frB1_2 := (frB1_1.setVal n0f (.int 0)).succ
                          cases ht1AL : t1.args.toList with
                          | nil => rw [ht1AL] at ht1A; cases ht1A
                          | cons ta0 r0 => cases r0 with
                            | cons _ _ => rw [ht1AL] at ht1A; cases ht1A
                            | nil =>
                              rw [ht1AL] at ht1A; simp only [beq_iff_eq] at ht1A
                              have ht1AEq : t1.args = #[ta0] := Array.toList_inj.mp (by simpa using ht1AL)
                              have hngt3 := step_goto_one_arg (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := frB1_2) (blk := nb1) (tgtBlk := nb3) (tgt := t1) (p0 := np) (a0 := ta0)
                                (val := .int 0) (rest := rest) (s := s) (w := w)
                                hnf (by simp [frB1_2, frB1_1, frB1, fr4, fr3, fr2, fr1, fr0, frame0, hn1])
                                (by rw [← Array.getElem?_toList, hns1]; rfl) rfl
                                hnt1 (by rw [ht1B]; exact hn3) hnp3Eq ht1AEq
                                (by rw [ht1A]; exact succ_setVal_env_self (by simp [frB1_1, frB1, fr4, fr3, fr2, fr1, h0sz, hn0fLt]))
                                (by simp [frB1_2, frB1_1, frB1, fr4, fr3, fr2, fr1, h0sz, hnpLt])
                              let frB3 := frB1_2.jumpArgs t1.block [np] [.int 0]
                              have hret : AtReturn frB3 (.int 0) :=
                                atReturn_some_ds hnf (by simp [frB3, ht1B, frB1_2, frB1_1, frB1, fr4, fr3, fr2, fr1, fr0, frame0, hn3])
                                  (by rw [← Array.getElem?_toList, hns3]; rfl) hnt3 rfl
                                  (by simp [frB3, frB1_2, frB1_1, frB1, fr4, fr3, fr2, fr1, fr0, frame0])
                                  (by simp [frB3, frB1_2, frB1_1, frB1, fr4, fr3, fr2, fr1, fr0, frame0])
                                  (by rw [hro]; simp only [frB3, jumpArgs_one_env]; exact setVal_env_self (by simp [frB1_2, frB1_1, frB1, fr4, fr3, fr2, fr1, h0sz, hnpLt]))
                              exact ⟨fr0, s, w, frB3, hent,
                                hPre3.trans ((Steps.single hnst3).trans ((Steps.single hnbr0).trans
                                  ((Steps.single hnst10).trans ((Steps.single hnst11).trans (.single hngt3))))), hret⟩
                        · -- base ≤ csz -> return (csz - base) % 2^64
                          have hle : base ≤ csz := Nat.le_of_not_lt hgt
                          have hdiffLt : csz - base < 2 ^ 256 := by omega
                          have hsubU : (csz + (2 ^ 256 - base)) % 2 ^ 256 = csz - base := by omega
                          have hnotlt : ¬(csz < base) := by omega
                          obtain ⟨env3, hbv3, hbm1_3⟩ := hbody_step_ok_ds hbm1_2 (by
                            refine Eq.trans (stepInst_gt_u256 (a := base) (b := csz) (by simp only [evalOp, Std.TreeMap.getElem?_insert_self]) (by simp only [evalOp]; rw [insert_ne (Ne.symm hndU.2.1.1), Std.TreeMap.getElem?_insert_self])) (by simp only [hgt, ↓reduceIte]; rfl))
                          have he3 := bindVals_one_eq hbv3; subst he3
                          have h1eq := hbody_nil_eq hbm1_3; subst h1eq
                          have hblks3 := hblocks_br_next_ds (cond := false) h1t (by simp [evalOp]) hres1
                          simp only [Bool.false_eq_true, ↓reduceIte] at hblks3
                          obtain ⟨bo3, hbm3, hres3⟩ := hblocks_step_body hb3 hb3p hblks3
                          rw [h3b] at hbm3
                          obtain ⟨env4, hbv4, hbm3_1⟩ := hbody_step_ok_ds hbm3 (by
                            simp [stepInst, evalOp, insert_ne (Ne.symm hndU.1.2.2), insert_ne (Ne.symm hndU.1.2.1),
                              insert_ne (Ne.symm hndU.1.1), hp0]; exact ⟨rfl, rfl⟩)
                          have he4 := bindVals_one_eq hbv4; subst he4
                          obtain ⟨env5, hbv5, hbm3_2⟩ := hbody_step_ok_ds hbm3_1
                            (stepInst_usubo_u256_ok
                              (by simp only [evalOp]; rw [insert_ne hvB2C, insert_ne (Ne.symm hndU.2.1.2), insert_ne (Ne.symm hndU.2.1.1), Std.TreeMap.getElem?_insert_self])
                              (by simp only [evalOp, Std.TreeMap.getElem?_insert_self]) hcszLt hle)
                          have he5 := bindVals_two_eq hbv5; subst he5
                          have h3eq := hbody_nil_eq hbm3_2; subst h3eq
                          have hblks6 := hblocks_br_next_ds (cond := false) h3t (by simp [evalOp]) hres3
                          simp only [Bool.false_eq_true, ↓reduceIte] at hblks6
                          obtain ⟨bo6, hbm6, hres6⟩ := hblocks_step_body hb6 hb6p hblks6
                          rw [h6b] at hbm6
                          obtain ⟨oDt, hcdt, hcontDt⟩ := hbody_call_out_ds (vs := [.int 256 (csz - base)]) hbm6 (by
                            simp only [List.mapM_cons, List.mapM_nil, evalOp, Option.pure_def]
                            rw [insert_ne hvOD, Std.TreeMap.getElem?_insert_self]; rfl)
                          -- N: nb0 -> nb2
                          have hcmpF : Fe.Sem.IntTy.compare .gt (base : Int) (csz : Int) = false := by
                            simp [Fe.Sem.IntTy.compare]; omega
                          rw [hcmpF] at hnst3
                          let fr4 := (fr3.setVal nGt (.bool false)).succ
                          have hnbr0 := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                            (fr := fr4) (blk := nb0) (tgtBlk := nb2) (cond := false) (rest := rest) (s := s) (w := w)
                            hnf (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0])
                            (by rw [← Array.getElem?_toList, hns0]; rfl) rfl
                            hnt0 (by rw [hcG]; exact succ_setVal_env_self (by simp [fr3, fr2, fr1, h0sz, hnGtLt]))
                            (by simp [fr4, fr3, fr2, fr1, fr0, frame0, heGB, hn2]) hp2 (by simp [heGA])
                          simp only [Bool.false_eq_true, ↓reduceIte, heGB] at hnbr0
                          let frB2 := fr4.jumpArgs 2 [] []
                          have hSt2 : ∀ (k : Nat) st_k, (([⟨s20, .define nB2 (.load pl2 md2)⟩, ⟨s21, .define nDiff (.binary (.sub .checked) lD rD)⟩,
                              ⟨s22, .define nDt (.call sp22 gDtN aDt eDt)⟩, ⟨s23, .define nDtf (.forward fDt)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb2.statements[k]? = some st_k := by
                            intro k st_k hk; rw [← Array.getElem?_toList, hns2]; exact hk
                          have hnst20 := step_load_capField0 (host := specHost regionLen creations) (I := I)
                            (fr := frB2) (blk := nb2) (rest := rest) (s := s) (w := w)
                            ⟨hnf, by simp [frB2, fr4, fr3, fr2, fr1, fr0, frame0, hn2], hSt2 0 _ rfl, rfl⟩
                            (placeBase_capTarget_eq hpl2B) hpl2PEq (by
                              simp only [frB2, jumpArgs_nil_env, fr4, succ_setVal_env_ne hndN.1.2.2.2,
                                fr3, succ_setVal_env_ne hndN.1.2.2.1, fr2, succ_setVal_env_ne hndN.1.2.1,
                                fr1, succ_setVal_env_ne hndN.1.1]
                              simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega])
                            hcap0 hc hget rfl (by simp [frB2, fr4, fr3, fr2, fr1, h0sz, hnB2Lt])
                          let frB2_1 := (frB2.setVal nB2 (.int base)).succ
                          have hviCs : isIntTy P (b.values[nCs]!.ty) 256 false = true := by
                            obtain ⟨vi, ty, hvi, hty, hti⟩ := isU256Val_spec htyCs
                            have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
                            have hEq : b.values[nCs]! = vi := by rw [getElem!_pos b.values nCs hlt]; exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
                            rw [hEq]; simp [isIntTy, hty, hti]
                          have hnst21 := step_define_u256_bin (P := P) (host := specHost regionLen creations) (I := I)
                            (fr := frB2_1) (blk := nb2) (rest := rest) (s := s) (w := w)
                            ⟨hnf, by simp [frB2_1, frB2, fr4, fr3, fr2, fr1, fr0, frame0, hn2], hSt2 1 _ rfl, rfl⟩
                            (by rw [hlD]; simp only [frB2_1, succ_setVal_env_ne hnB2Cs.symm, frB2, jumpArgs_nil_env,
                                fr4, succ_setVal_env_ne hndN.2.2.1.2, fr3, succ_setVal_env_ne hndN.2.2.1.1]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnCsLt]))
                            (by rw [hrD]; exact succ_setVal_env_self (by simp [frB2, fr4, fr3, fr2, fr1, h0sz, hnB2Lt]))
                            (by rw [hlD]; exact htyCs)
                            (by rw [hlD]; exact binaryValue_u256_subChecked hviCs hcszLt hle)
                            (by simp [frB2_1, frB2, fr4, fr3, fr2, fr1, h0sz, hnDiffLt])
                          let frB2_2 := (frB2_1.setVal nDiff (.int ((csz - base : Nat) : Int))).succ
                          obtain ⟨heDt, hmaDt⟩ := mapM_args_1_ds (fr := frB2_2) haDt
                            (by exact succ_setVal_env_self (by simp [frB2_1, frB2, fr4, fr3, fr2, fr1, h0sz, hnDiffLt]))
                          subst heDt
                          have hdtBody : (nBodyOf P gDtN).isSome = true := by
                            unfold downcastTruncateU64Ok at hdtOk
                            cases hbd : bodyOf P gDtN with | none => cases hfu : S.module.func? gDtU <;> simp [hbd, hfu] at hdtOk | some _ => exact bodyOf_nBodyOf_isSome hbd
                          obtain ⟨hcdtU, hcdtN⟩ := downcastTruncateU64_sound (regionLen := regionLen) (creations := creations)
                            (rest := { frB2_2 with work := [], pending := some ⟨.define nDt, #[]⟩ } :: rest)
                            (s := s) (w := w) hdtOk hdiffLt hcdt
                          subst hcdtU
                          let res64 : Nat := (csz - base) % 2 ^ 64
                          have hmodI : (((csz - base : Nat) : Int) % (2 ^ 64 : Int)) = (res64 : Int) := by
                            dsimp only [res64]; omega
                          rw [hmodI] at hcdtN
                          obtain ⟨env6, hbv6, hbm6_1⟩ := hcontDt
                          have he6 := bindVals_one_eq hbv6; subst he6
                          have h6eq := hbody_nil_eq hbm6_1; subst h6eq
                          have hblks4 := hblocks_jump_next_ds h6t hres6
                          have hmodLt : res64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
                          obtain ⟨bo4, hbm4, hres4⟩ := hblocks_phi1_next (v := .int 64 res64) hb4 h4p harm6 (by simp [evalOp, res64])
                            (by simp only [Fe.Sonatina.H.Val.fitsIn, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]; exact hmodLt) hblks4
                          rw [h4b] at hbm4; have h4eq := hbody_nil_eq hbm4; subst h4eq
                          refine ⟨res64, hmodLt, hblocks_ret_vals_ds h4t (by simp [evalOp]) hres4, ?_⟩
                          have hnst22 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                            ⟨hnf, by simp [frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, fr0, frame0, hn2], hSt2 2 _ rfl, rfl⟩
                            hmaDt hdtBody (by simp [frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, h0sz, hnDtLt])
                            (by simp [frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, fr0, frame0]) hcdtN
                          let frB2_3 := (frB2_2.setVal nDt (.int res64)).succ
                          have hnst23 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                            (fr := frB2_3) (blk := nb2) (rest := rest) (s := s) (w := w)
                            ⟨hnf, by simp [frB2_3, frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, fr0, frame0, hn2], hSt2 3 _ rfl, rfl⟩
                            (by rw [hfDt]; exact succ_setVal_env_self (by simp [frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, h0sz, hnDtLt]))
                            (by simp [frB2_3, frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, h0sz, hnDtfLt])
                          let frB2_4 := (frB2_3.setVal nDtf (.int res64)).succ
                          cases ht2AL : t2.args.toList with
                          | nil => rw [ht2AL] at ht2A; cases ht2A
                          | cons ta0 r0 => cases r0 with
                            | cons _ _ => rw [ht2AL] at ht2A; cases ht2A
                            | nil =>
                              rw [ht2AL] at ht2A; simp only [beq_iff_eq] at ht2A
                              have ht2AEq : t2.args = #[ta0] := Array.toList_inj.mp (by simpa using ht2AL)
                              have hngt3 := step_goto_one_arg (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := frB2_4) (blk := nb2) (tgtBlk := nb3) (tgt := t2) (p0 := np) (a0 := ta0)
                                (val := .int res64) (rest := rest) (s := s) (w := w)
                                hnf (by simp [frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, fr0, frame0, hn2])
                                (by rw [← Array.getElem?_toList, hns2]; rfl) rfl
                                hnt2 (by simp [frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, fr0, frame0, ht2B, hn3]) hnp3Eq ht2AEq
                                (by rw [ht2A]; exact succ_setVal_env_self (by simp [frB2_3, frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, h0sz, hnDtfLt]))
                                (by simp [frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, h0sz, hnpLt])
                              let frB3 := frB2_4.jumpArgs t2.block [np] [.int res64]
                              have hret : AtReturn frB3 (.int res64) :=
                                atReturn_some_ds hnf (by simp [frB3, ht2B, frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, fr0, frame0, hn3])
                                  (by rw [← Array.getElem?_toList, hns3]; rfl) hnt3 rfl
                                  (by simp [frB3, frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, fr0, frame0])
                                  (by simp [frB3, frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, fr0, frame0])
                                  (by rw [hro]; simp only [frB3, jumpArgs_one_env]; exact setVal_env_self (by simp [frB2_4, frB2_3, frB2_2, frB2_1, frB2, fr4, fr3, fr2, fr1, h0sz, hnpLt]))
                              exact ⟨fr0, s, w, frB3, hent,
                                hPre3.trans ((Steps.single hnst3).trans ((Steps.single hnbr0).trans
                                  (hnst20.trans ((Steps.single hnst21).trans (hnst22.trans ((Steps.single hnst23).trans (.single hngt3))))))), hret⟩
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-- `<std::evm::calldata::CallData as core::abi::ByteInput>::len`. -/
def callDataLenOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 1 [0] && b.blocks.size == 1 &&
    match f.params, f.blocks.head?, b.blocks[0]? with
    | [(p0, t0)], some b0, some nb0 =>
      isSingleI256Struct U t0 && b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term, nb0.statements.toList, nb0.terminator with
          | [⟨[(vSz, .int 64)], .base (.call gSzU [.var p0'])⟩,
             ⟨[(vOut, .int 256)], .base (.cast .zext (.var vSz') (.int 256))⟩],
            .base (.ret [.var vOut']),
            [⟨_, .define nSz (.call _ gSzN aSz eSz)⟩,
             ⟨_, .define nOut (.scalarCast sOp dstTy)⟩],
            .return (some ro) =>
            p0' == p0 && vSz' == vSz && vOut' == vOut &&
            nSz < b.values.size && nOut < b.values.size &&
            callDataSizeOk P U gSzU gSzN && callArgsIs aSz eSz [0] &&
            sOp.value == nSz && isIntTy P dstTy 256 false &&
            (match b.values[nSz]? with | some vi => isIntTy P vi.ty 64 false | none => false) &&
            ro.value == nOut
          | _, _, _, _ => false
        | none => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

theorem callDataLen_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {c : Nat} {path : List CellStep} {x : Value}
    {base : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : callDataLenOk P S.module gU gN = true)
    (hwrel : WorldRel w st)
    (hc : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg #[.int base]))
    (hbase : base < 2 ^ 256)
    (hrun : ExecFunc S I gU [.agg [.int 256 base]] st o) :
    ∃ (inLen : Nat), inLen < 2 ^ 64 ∧
      o = .ret [.int 256 inLen] st ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c path)] #[] rest s w (.int inLen) s w := by
  unfold callDataLenOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 t0 b0 nb0
      simp only [Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff, and_assoc] at hrest
      obtain ⟨_, hb0p, hb0b, _, hrest⟩ := hrest
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            rename_i vSz gSzU p0' vOut vSz' vOut' s0 nSz sp0 gSzN aSz eSz s1 nOut sOp dstTy ro h1b h1t hns0 hnt0
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hb1s
            obtain ⟨rfl, rfl, rfl, hnSzLt, hnOutLt, hszOk, haSz, hsOp, hdstTy, hsrcTy, hro⟩ := hb1s
            cases hviSz : b.values[nSz]? with
            | none => rw [hviSz] at hsrcTy; cases hsrcTy
            | some viSz =>
              rw [hviSz] at hsrcTy
              obtain ⟨env0, hp0, hblks0⟩ := execFunc_enter_1 hf hp hb0 hrun
              obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
              rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
              have hblks1 := hblocks_jump_next_ds ht0 hres0
              obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
              rw [h1b] at hbm1
              obtain ⟨oSz, hcsz, hcontSz⟩ := hbody_call_out_ds (vs := [.agg [.int 256 base]]) hbm1 (by simp [evalOp, hp0])
              have hnf := simpleBody_noFlags hsb
              have hent0 := simpleBody_entry hsb
              have hvalLe := simpleBody_valLe hsb
              have hent := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
                (v0 := .ref (.cell c path)) (s := s) (w := w) hb hsb
                (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
              let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c path))
              have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
              have hSt0 : ∀ (k : Nat) st_k, (([⟨s0, .define nSz (.call sp0 gSzN aSz eSz)⟩,
                  ⟨s1, .define nOut (.scalarCast sOp dstTy)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb0.statements[k]? = some st_k := by
                intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
              obtain ⟨heSz, hmaSz⟩ := mapM_args_1_ds (fr := fr0) haSz
                (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
              subst heSz
              have hszBody : (nBodyOf P gSzN).isSome = true := by
                unfold callDataSizeOk at hszOk
                cases hbs : bodyOf P gSzN with | none => cases hfu : S.module.func? gSzU <;> simp [hbs, hfu] at hszOk | some _ => exact bodyOf_nBodyOf_isSome hbs
              obtain ⟨sz64, hsz64Lt, hcszU, hcszN⟩ := callDataSize_sound (regionLen := regionLen) (creations := creations)
                (rest := { fr0 with work := [], pending := some ⟨.define nSz, #[]⟩ } :: rest)
                hszOk hwrel hc hget hbase hcsz
              subst hcszU
              obtain ⟨env1, hbv1, hbm1_1⟩ := hcontSz
              have he1 := bindVals_one_eq hbv1; subst he1
              have hsz64Mod : ((sz64 : Int) % (2 ^ 256 : Int)).toNat = sz64 := by omega
              obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1 (by
                simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.castVal,
                  Fe.Sonatina.H.Ty.value, Fe.Sonatina.CastOp.eval, Fe.Sonatina.H.State.word,
                  Fe.Sonatina.H.Val.word, Fe.Sonatina.H.Val.isScalar,
                  Fe.Sonatina.Ty.bits, Fe.Sonatina.H.widths, Fe.Sonatina.wrap,
                  ↓reduceIte, hsz64Mod]; rfl)
              have he2 := bindVals_one_eq hbv2; subst he2
              have h1eq := hbody_nil_eq hbm1_2; subst h1eq
              refine ⟨sz64, hsz64Lt, hblocks_ret_vals_ds h1t (by simp [evalOp]) hres1, ?_⟩
              have hnst0 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩
                hmaSz hszBody (by rw [h0sz]; exact hnSzLt) (by simp [fr0, frame0]) hcszN
              let fr1 := (fr0.setVal nSz (.int sz64)).succ
              have hcast : (castValue P (P.types.size + 1) viSz.ty dstTy (.int sz64) : InterpM Env World Value) = pure (.int sz64) := by
                apply Fold.castP_eq
                unfold isIntTy at hsrcTy hdstTy
                cases hi1 : P.types[viSz.ty]? with
                | none => simp [hi1] at hsrcTy
                | some ti1 =>
                  cases hi2 : P.types[dstTy]? with
                  | none => simp [hi2] at hdstTy
                  | some ti2 =>
                    simp only [hi1, beq_iff_eq] at hsrcTy
                    simp only [hi2, beq_iff_eq] at hdstTy
                    have hof : oneField ti1 = none := by unfold oneField fieldTys; rw [hsrcTy]; rfl
                    have hwrap : ({ bits := 256, signed := false } : Fe.Sem.IntTy).wrap (sz64 : Int) = (sz64 : Int) := by
                      simp only [Fe.Sem.IntTy.wrap, Fe.Sem.IntTy.ofPattern, Fe.Sem.IntTy.pattern,
                        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                      have hmod : (sz64 : Int) % (2 ^ 256 : Nat) = (sz64 : Int) :=
                        Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr (by omega))
                      rw [hmod]
                      simp only [Int.toNat_natCast, Nat.mod_eq_of_lt (by omega : sz64 < 2 ^ 256)]
                    simp only [Fold.castP, Fold.castWrapP, Option.bind_eq_bind, hi1, hi2,
                      Option.bind_some, hof, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                      hsrcTy, hdstTy, hwrap]
              have hnst1 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w
                  ⟨(fr1.setVal nOut (.int sz64)).succ :: rest⟩ s w := by
                unfold StepTo; rw [step_atStmt P _ ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩]
                have hvt : (fr1.valueTy nSz : InterpM Env World TypeId) = pure viSz.ty := by
                  simp [Frame.valueTy, fr1, fr0, frame0, hviSz, expectSome_some]
                have hv1 : fr1.env[nSz]? = some (some (.int sz64)) :=
                  succ_setVal_env_self (by rw [h0sz]; exact hnSzLt)
                have hdef1 : (fr1.define nOut (.int sz64) : InterpM Env World Frame) = pure (fr1.setVal nOut (.int sz64)) :=
                  define_eq (by simp [fr1, h0sz, hnOutLt])
                have hnx1 := next_eq (ρ := Env) (σ := World) (fr := fr1.setVal nOut (.int sz64)) hnf (by simp [fr1, fr0, frame0, hent0, hn0]) (hSt0 1 _ rfl)
                simp only [execStatement, statementWork, evalExpr, Frame.value, hsOp,
                  hvt, hv1, hcast, pure_bind, hdef1, hnx1]
                rfl
              let fr2 := (fr1.setVal nOut (.int sz64)).succ
              have hret : AtReturn fr2 (.int sz64) :=
                atReturn_some_ds hnf (by simp [fr2, fr1, fr0, frame0, hent0, hn0])
                  (by rw [← Array.getElem?_toList, hns0]; rfl) hnt0 rfl
                  (by simp [fr2, fr1, fr0, frame0]) (by simp [fr2, fr1, fr0, frame0])
                  (by rw [hro]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnOutLt]))
              exact ⟨fr0, s, w, fr2, hent, hnst0.trans (.single hnst1), hret⟩
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-- `core::abi::copy_dynamic_payload_from<Sol, CallData>`. -/
def copyDynPayloadFromOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 2 [0] && b.blocks.size == 1 &&
    match f.params, f.blocks.head?, b.blocks[0]? with
    | [(p0, t0), (p1, .int 256)], some b0, some nb0 =>
      isSingleI256Struct U t0 && p0 != p1 && b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term, nb0.statements.toList, nb0.terminator with
          | [⟨[(vLen, .int 256)], .base (.call gLenU [.var p0a])⟩,
             ⟨[(vRes, _)], .base (.call gWilU [.var p0b, .var p1a, .var vLen'])⟩],
            .base (.ret [.var vRes']),
            [⟨_, .define nLen0 (.call _ gLenN aLen eLen)⟩,
             ⟨_, .define nLen (.forward fLen)⟩,
             ⟨_, .define nRes (.call _ gWilN aWil eWil)⟩],
            .return (some ro) =>
            p0a == p0 && p0b == p0 && p1a == p1 && vLen != p0 && vLen != p1 && vLen' == vLen && vRes' == vRes &&
            nLen0 < b.values.size && nLen < b.values.size && nRes < b.values.size &&
            nLen0 != 0 && nLen0 != 1 && nLen != 0 && nLen != 1 &&
            callDataLenOk P U gLenU gLenN && callArgsIs aLen eLen [0] &&
            fLen.value == nLen0 &&
            copyDynPayloadWithInputLenOk P U gWilU gWilN && callArgsIs aWil eWil [0, 1, nLen] &&
            ro.value == nRes
          | _, _, _, _ => false
        | none => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

theorem copyDynPayloadFrom_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU : String} {gN : FuncId} {G : W} {s : InterpState} {w : World}
    {st : Fe.Sonatina.H.State} {o : FOut} {c : Nat} {path : List CellStep} {x : Value}
    {base pos : Nat} {rest : List Frame}
    (hok : copyDynPayloadFromOk P S.module gU gN = true)
    (hrel : StRel G s w st)
    (hbud : st.heapReq + 2 ^ 64 < Fe.Sonatina.H.heapBudget)
    (hc : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg #[.int base]))
    (hbase : base < 2 ^ 256) (hpos : pos < 2 ^ 256)
    (hrun : ExecFunc S I gU [.agg [.int 256 base], .int 256 pos] st o) :
    (∃ (G' : W) (w' : World) (st' : Fe.Sonatina.H.State) (e : HeapEntry) (len : Nat),
      let enc := 32 + ((len + 31) / 32) * 32
      len ≤ maxDynLen ∧ enc < 2 ^ 64 ∧ e ∈ G'.heap ∧ e.len = enc ∧
      G ≤ G' ∧ G'.objs = G.objs ∧ G'.spent ≤ G.spent + 2 ^ 64 ∧ StRel G' s w' st' ∧
      (∀ j < enc, Written G' e.block j) ∧
      o = .ret [.agg [.ptr e.block 0, .int 256 len, .int 256 enc]] st' ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.ref (.cell c path), .int pos] #[] rest s w
        (.agg #[.ptr e.addr, .int len, .int enc]) s w') ∨
    (o = .halt (.ends (.error (.revert .empty))) ∧
      ExitsWith P (specHost regionLen creations) I gN #[.ref (.cell c path), .int pos] #[] rest s w
        (.revert .empty)) := by
  unfold copyDynPayloadFromOk at hok
  cases hf : S.module.func? gU with
  | none => rw [hf] at hok; cases hok
  | some f =>
    cases hb : bodyOf P gN with
    | none => rw [hf, hb] at hok; cases hok
    | some b =>
      rw [hf, hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest
      split at hrest; swap; · cases hrest
      rename_i p0 t0 p1 b0 nb0
      simp only [Bool.and_eq_true, bne_iff_ne, List.isEmpty_iff, Array.isEmpty_iff, and_assoc] at hrest
      obtain ⟨_, hne, hb0p, hb0b, _, hrest⟩ := hrest
      cases ht0 : b0.term with
      | base bt0 =>
        cases bt0 with
        | jump bid1 =>
          rw [ht0] at hrest; dsimp only at hrest
          cases hb1 : f.block? bid1 with
          | none => rw [hb1] at hrest; cases hrest
          | some b1 =>
            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
            obtain ⟨hb1p, hb1s⟩ := hrest
            split at hb1s; swap; · cases hb1s
            rename_i vLen gLenU p0a vRes _ gWilU p0b p1a vLen' vRes'
                s0 nLen0 sp0 gLenN aLen eLen s1 nLen fLen s2 nRes sp2 gWilN aWil eWil ro h1b h1t hns0 hnt0
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hb1s
            obtain ⟨rfl, rfl, rfl, hvL0, hvL1, rfl, rfl, hnLen0Lt, hnLenLt, hnResLt, hnL00, hnL01, hnL0, hnL1,
                hlenOk, haLen, hfLen, hwilOk, haWil, hro⟩ := hb1s
            obtain ⟨env0, hp0, hp1U, hblks0⟩ := execFunc_enter_2 hf hp hne hb0 hrun
            obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
            rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
            have hblks1 := hblocks_jump_next_ds ht0 hres0
            obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
            rw [h1b] at hbm1
            obtain ⟨oL, hcl, hcontL⟩ := hbody_call_out_ds (vs := [.agg [.int 256 base]]) hbm1 (by simp [evalOp, hp0])
            have hnf := simpleBody_noFlags hsb
            have hent0 := simpleBody_entry hsb
            have hvalLe := simpleBody_valLe hsb
            have hent := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
              (v0 := .ref (.cell c path)) (v1 := .int pos) (s := s) (w := w) hb hsb
              (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
            let fr0 := ((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell c path))).setVal 1 (.int pos)
            have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
            have hSt0 : ∀ (k : Nat) st_k, (([⟨s0, .define nLen0 (.call sp0 gLenN aLen eLen)⟩,
                ⟨s1, .define nLen (.forward fLen)⟩, ⟨s2, .define nRes (.call sp2 gWilN aWil eWil)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb0.statements[k]? = some st_k := by
              intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
            obtain ⟨heLen, hmaLen⟩ := mapM_args_1_ds (fr := fr0) haLen
              (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
            subst heLen
            have hlenBody : (nBodyOf P gLenN).isSome = true := by
              unfold callDataLenOk at hlenOk
              cases hbl : bodyOf P gLenN with | none => cases hfu : S.module.func? gLenU <;> simp [hbl, hfu] at hlenOk | some _ => exact bodyOf_nBodyOf_isSome hbl
            obtain ⟨inLen, hinLen64, hclU, hclN⟩ := callDataLen_sound (regionLen := regionLen) (creations := creations)
              (rest := { fr0 with work := [], pending := some ⟨.define nLen0, #[]⟩ } :: rest)
              hlenOk hrel.world hc hget hbase hcl
            subst hclU
            obtain ⟨env1, hbv1, hbm1_1⟩ := hcontL
            have he1 := bindVals_one_eq hbv1; subst he1
            have hnst0 := steps_call_body_define (host := specHost regionLen creations) (I := I)
              ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩
              hmaLen hlenBody (by rw [h0sz]; exact hnLen0Lt) (by simp [fr0, frame0]) hclN
            let fr1 := (fr0.setVal nLen0 (.int inLen)).succ
            have hnst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
              (fr := fr1) (blk := nb0) (rest := rest) (s := s) (w := w)
              ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩
              (by rw [hfLen]; exact succ_setVal_env_self (by rw [h0sz]; exact hnLen0Lt))
              (by simp [fr1, h0sz, hnLenLt])
            let fr2 := (fr1.setVal nLen (.int inLen)).succ
            obtain ⟨oW, hcw, hcontW⟩ := hbody_call_out_ds (vs := [.agg [.int 256 base], .int 256 pos, .int 256 inLen]) hbm1_1 (by
              simp [evalOp, insert_ne hvL0, insert_ne hvL1, hp0, hp1U])
            obtain ⟨heWil, hmaWil⟩ := mapM_args_3_ds (fr := fr2) haWil
              (by rw [show fr2.env[0]? = fr1.env[0]? from succ_setVal_env_ne hnL0.symm,
                      show fr1.env[0]? = fr0.env[0]? from succ_setVal_env_ne hnL00.symm]
                  simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
              (by rw [show fr2.env[1]? = fr1.env[1]? from succ_setVal_env_ne hnL1.symm,
                      show fr1.env[1]? = fr0.env[1]? from succ_setVal_env_ne hnL01.symm]
                  simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
              (by exact succ_setVal_env_self (by simp [fr1, h0sz, hnLenLt]))
            subst heWil
            have hwilBody : (nBodyOf P gWilN).isSome = true := by
              unfold copyDynPayloadWithInputLenOk at hwilOk
              cases hbw : bodyOf P gWilN with | none => cases hfu : S.module.func? gWilU <;> simp [hbw, hfu] at hwilOk | some _ => exact bodyOf_nBodyOf_isSome hbw
            rcases copyDynPayloadWithInputLen_sound (regionLen := regionLen) (creations := creations)
                (rest := { fr2 with work := [], pending := some ⟨.define nRes, #[]⟩ } :: rest)
                hwilOk hrel hbud hc hget hbase hpos (by omega) hcw with
              ⟨G', w', st', e, len, hlenMax, henc64, heMem, heLen, hGle, hobjs, hsp, hrel', hwr', hcwU, hcwN⟩ | ⟨hcwU, hcwEx⟩
            · subst hcwU
              obtain ⟨env2, hbv2, hbm1_2⟩ := hcontW
              have he2 := bindVals_one_eq hbv2; subst he2
              have h1eq := hbody_nil_eq hbm1_2; subst h1eq
              have hnst2 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩
                hmaWil hwilBody (by simp [fr2, fr1, h0sz, hnResLt]) (by simp [fr2, fr1, fr0, frame0]) hcwN
              let fr3 := (fr2.setVal nRes (.agg #[.ptr e.addr, .int len, .int (32 + ((len + 31) / 32) * 32)])).succ
              have hret : AtReturn fr3 (.agg #[.ptr e.addr, .int len, .int (32 + ((len + 31) / 32) * 32)]) :=
                atReturn_some_ds hnf (by simp [fr3, fr2, fr1, fr0, frame0, hent0, hn0])
                  (by rw [← Array.getElem?_toList, hns0]; rfl) hnt0 rfl
                  (by simp [fr3, fr2, fr1, fr0, frame0]) (by simp [fr3, fr2, fr1, fr0, frame0])
                  (by rw [hro]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnResLt]))
              exact .inl ⟨G', w', st', e, len, hlenMax, henc64, heMem, heLen, hGle, hobjs, hsp, hrel', hwr',
                hblocks_ret_vals_ds h1t (by simp [evalOp]) hres1,
                ⟨fr0, s, w, fr3, hent, hnst0.trans ((Steps.single hnst1).trans hnst2), hret⟩⟩
            · subst hcwU; subst hcontW
              obtain ⟨mE, sE, wE, hstE, hexitE⟩ := steps_call_body_exit (host := specHost regionLen creations) (I := I)
                ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩ hmaWil hwilBody hcwEx
              exact .inr ⟨hres1, .inr ⟨fr0, s, w, mE, sE, wE, hent, hnst0.trans ((Steps.single hnst1).trans hstE), hexitE⟩⟩
        | _ => rw [ht0] at hrest; cases hrest
      | _ => rw [ht0] at hrest; cases hrest

/-! ## Section 3: Top-Level `decode_from_bounded` and `decode_from` Recognizers & Soundness -/

/-- Shared tail check for `decode_from[_bounded]` after calling `copy_dynamic_payload_from[_with_input_len]`. -/
def decodeFromBoundedOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 3 [0] && b.blocks.size == 1 &&
    (match b.values[0]? with
     | some vi0 => match P.types[vi0.ty]? with
       | some ti0 => match ti0.kind with | .capability _ _ => true | _ => false
       | none => false
     | none => false) &&
    match f.params, f.blocks.head?, b.blocks[0]? with
    | [(p0, t0), (p1, .int 256), (p2, .int 256)], some b0, some nb0 =>
      isSingleI256Struct U t0 && [p0, p1, p2].Nodup && b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term, nb0.statements.toList, nb0.terminator with
          | [⟨[(vCop, _)], .base (.call gCopU [.var p0a, .var p1a, .var p2a])⟩,
             ⟨[(vPtr, .int 256)], .extractConst (.var vCop1) 0⟩,
             ⟨[(vLen, .int 256)], .extractConst (.var vCop2) 1⟩,
             ⟨[(vUsize, .int 256)], .base (.call gW2UU [.var vLen1])⟩,
             ⟨[(vEnc, .int 256)], .extractConst (.var vCop3) 2⟩,
             ⟨[(vOut, _)], .base (.call gFvU [.var vPtr1, .var vUsize1, .var vEnc1])⟩],
            .base (.ret [.var vOut']),
            [⟨_, .define nCop0 (.call _ gCopN aCop eCop)⟩,
             ⟨_, .define nCop (.forward fCop)⟩,
             ⟨_, .define nPtr (.projectValue pPtr pthPtr)⟩,
             ⟨_, .define nLen (.projectValue pLen pthLen)⟩,
             ⟨_, .define nUsize (.call _ gW2UN aW2U eW2U)⟩,
             ⟨_, .define nEnc (.projectValue pEnc pthEnc)⟩,
             ⟨_, .define nOut (.call _ gFvN aFv eFv)⟩],
            .return (some ro) =>
            p0a == p0 && p1a == p1 && p2a == p2 &&
            [vCop, vPtr, vLen, vUsize, vEnc, vOut].Nodup &&
            vCop1 == vCop && vCop2 == vCop && vCop3 == vCop &&
            vLen1 == vLen && vPtr1 == vPtr && vUsize1 == vUsize && vEnc1 == vEnc && vOut' == vOut &&
            nCop0 < b.values.size && nCop < b.values.size && nPtr < b.values.size && nLen < b.values.size &&
            nUsize < b.values.size && nEnc < b.values.size && nOut < b.values.size &&
            [nCop0, nCop, nPtr, nLen, nUsize, nEnc, nOut].Nodup &&
            copyDynPayloadWithInputLenOk P U gCopU gCopN && callArgsIs aCop eCop [0, 1, 2] &&
            fCop.value == nCop0 && pPtr.value == nCop && pthPtr == #[.field 0] &&
            pLen.value == nCop && pthLen == #[.field 1] &&
            wordToUsizeOk P U gW2UU gW2UN && callArgsIs aW2U eW2U [nLen] &&
            pEnc.value == nCop && pthEnc == #[.field 2] &&
            fromValidatedAbiTailOk P U gFvU gFvN && callArgsIs aFv eFv [nPtr, nUsize, nEnc] &&
            ro.value == nOut
          | _, _, _, _ => false
        | none => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

def decodeFromOk (P : Program) (U : HModule) (gU : String) (gN : FuncId) : Bool :=
  match U.func? gU, bodyOf P gN with
  | some f, some b =>
    simpleBody P b 2 [0] && b.blocks.size == 1 &&
    (match b.values[0]? with
     | some vi0 => match P.types[vi0.ty]? with
       | some ti0 => match ti0.kind with | .capability _ _ => true | _ => false
       | none => false
     | none => false) &&
    match f.params, f.blocks.head?, b.blocks[0]? with
    | [(p0, t0), (p1, .int 256)], some b0, some nb0 =>
      isSingleI256Struct U t0 && p0 != p1 && b0.phis.isEmpty && b0.body.isEmpty && nb0.params.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term, nb0.statements.toList, nb0.terminator with
          | [⟨[(vCop, _)], .base (.call gCopU [.var p0a, .var p1a])⟩,
             ⟨[(vPtr, .int 256)], .extractConst (.var vCop1) 0⟩,
             ⟨[(vLen, .int 256)], .extractConst (.var vCop2) 1⟩,
             ⟨[(vUsize, .int 256)], .base (.call gW2UU [.var vLen1])⟩,
             ⟨[(vEnc, .int 256)], .extractConst (.var vCop3) 2⟩,
             ⟨[(vOut, _)], .base (.call gFvU [.var vPtr1, .var vUsize1, .var vEnc1])⟩],
            .base (.ret [.var vOut']),
            [⟨_, .define nCop0 (.call _ gCopN aCop eCop)⟩,
             ⟨_, .define nCop (.forward fCop)⟩,
             ⟨_, .define nPtr (.projectValue pPtr pthPtr)⟩,
             ⟨_, .define nLen (.projectValue pLen pthLen)⟩,
             ⟨_, .define nUsize (.call _ gW2UN aW2U eW2U)⟩,
             ⟨_, .define nEnc (.projectValue pEnc pthEnc)⟩,
             ⟨_, .define nOut (.call _ gFvN aFv eFv)⟩],
            .return (some ro) =>
            p0a == p0 && p1a == p1 &&
            [vCop, vPtr, vLen, vUsize, vEnc, vOut].Nodup &&
            vCop1 == vCop && vCop2 == vCop && vCop3 == vCop &&
            vLen1 == vLen && vPtr1 == vPtr && vUsize1 == vUsize && vEnc1 == vEnc && vOut' == vOut &&
            nCop0 < b.values.size && nCop < b.values.size && nPtr < b.values.size && nLen < b.values.size &&
            nUsize < b.values.size && nEnc < b.values.size && nOut < b.values.size &&
            [nCop0, nCop, nPtr, nLen, nUsize, nEnc, nOut].Nodup &&
            copyDynPayloadFromOk P U gCopU gCopN && callArgsIs aCop eCop [0, 1] &&
            fCop.value == nCop0 && pPtr.value == nCop && pthPtr == #[.field 0] &&
            pLen.value == nCop && pthLen == #[.field 1] &&
            wordToUsizeOk P U gW2UU gW2UN && callArgsIs aW2U eW2U [nLen] &&
            pEnc.value == nCop && pthEnc == #[.field 2] &&
            fromValidatedAbiTailOk P U gFvU gFvN && callArgsIs aFv eFv [nPtr, nUsize, nEnc] &&
            ro.value == nOut
          | _, _, _, _ => false
        | none => false
      | _ => false
    | _, _, _ => false
  | _, _ => false

/-- Top-level whole-function recognizer for `core::abi::{Bytes,DynString}::decode_from[_bounded]<CallData>`. -/
def bytesDecodeRecOk (B : Budgets) (P : Program) (U : HModule) (r : FnRec) : Bool :=
  !B.isEmpty && decide (2 ^ 64 ≤ budgetOf B r.symbol) &&
  match r.origin, r.params, r.ret with
  | .body fid [.snap (.agg (.cons (.word 256 false) .nil)), .word 256 false, .word 256 false] false,
    [⟨.param 0, .snap (.agg (.cons (.word 256 false) .nil))⟩, ⟨.param 1, .word 256 false⟩, ⟨.param 2, .word 256 false⟩],
    .dynString =>
    decodeFromBoundedOk P U r.symbol fid
  | .body fid [.snap (.agg (.cons (.word 256 false) .nil)), .word 256 false] false,
    [⟨.param 0, .snap (.agg (.cons (.word 256 false) .nil))⟩, ⟨.param 1, .word 256 false⟩],
    .dynString =>
    decodeFromOk P U r.symbol fid
  | _, _, _ => false

theorem bytesDecodeRecOk_budget {B : Budgets} {P : Program} {U : HModule} {r : FnRec}
    (h : bytesDecodeRecOk B P U r = true) : 2 ^ 64 ≤ budgetOf B r.symbol := by
  unfold bytesDecodeRecOk at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

theorem bytesDecodeRecOk_body {B : Budgets} {P : Program} {U : HModule} {r : FnRec}
    (h : bytesDecodeRecOk B P U r = true) :
    ∃ f func owner proj dimpl res body,
      r.func? = some f ∧ P.funcs[f]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  unfold bytesDecodeRecOk at h; simp only [Bool.and_eq_true] at h
  obtain ⟨-, hmatch⟩ := h
  generalize horig : r.origin = orig at hmatch; generalize hparams : r.params = ps at hmatch; generalize hret : r.ret = rt at hmatch
  split at hmatch
  · rename_i fid
    unfold decodeFromBoundedOk at hmatch
    cases hb : bodyOf P fid with
    | none => cases hfu : U.func? r.symbol <;> simp [hb, hfu] at hmatch
    | some b =>
      obtain ⟨fn, owner, proj, dimpl, res, hfn, hfk⟩ := bodyOf_func_kind hb
      exact ⟨fid, fn, owner, proj, dimpl, res, b, by simp [FnRec.func?, horig], hfn, hfk⟩
  · rename_i fid
    unfold decodeFromOk at hmatch
    cases hb : bodyOf P fid with
    | none => cases hfu : U.func? r.symbol <;> simp [hb, hfu] at hmatch
    | some b =>
      obtain ⟨fn, owner, proj, dimpl, res, hfn, hfk⟩ := bodyOf_func_kind hb
      exact ⟨fid, fn, owner, proj, dimpl, res, b, by simp [FnRec.func?, horig], hfn, hfk⟩
  · cases hmatch

private theorem enterSimpleBody2_eff_cap0 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {v0 : Value} {n1 : Nat} {effects : Array (Nat × Ref)}
    {vi0 : ValueInfo} {ti0 : TypeInfo} {ck0 : CapabilityKind} {tgt0 : TypeId}
    {s : InterpState} {w : World}
    (hfn : bodyOf P fid = some b) (hsb : simpleBody P b 2 [0] = true)
    (hvi0 : b.values[0]? = some vi0) (hti0 : P.types[vi0.ty]? = some ti0)
    (htk0 : ti0.kind = .capability ck0 tgt0) :
    match v0 with
    | .ref r =>
      EnterOk P host I fid #[.ref r, .int n1] effects s w
        (((frame0 fid b #[] s.cells.size).setVal 0 (.ref r)).setVal 1 (.int n1)) s w
    | _ =>
      let s0 : InterpState := { s with cells := s.cells.push (some v0), tys := s.tys.push tgt0 }
      EnterOk P host I fid #[v0, .int n1] effects s w
        (((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell s.cells.size []))).setVal 1 (.int n1)) s0 w := by
  obtain ⟨fn, o, p, d, r, hf, hk⟩ := bodyOf_func_kind hfn
  unfold simpleBody at hsb
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, and_assoc] at hsb
  obtain ⟨hent, hpc, hroots, hisz, hnf, hvsz, hinps⟩ := hsb
  have hrootsL : b.roots.toList = [] := by simp [hroots]
  let frInit := frame0 fid b #[] s.cells.size
  have hfrInit : Frame.mk fid b b.entry 0 (Array.replicate b.values.size none) #[] #[] none #[] []
      ((b.drops.map (·.flags)).getD #[]) = frInit := by
    simp [frInit, frame0, rootsFrom, hrootsL]
  have hfl : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
    applyFlags_eq (fr := frInit) (simpleNoFlags_noFlags hnf) _
  cases hinL : b.inputs.toList with
  | nil =>
    have : b.inputs.size = 0 := by rw [← Array.length_toList, hinL]; rfl
    omega
  | cons in0 r0 => cases r0 with
    | nil =>
      have : b.inputs.size = 1 := by rw [← Array.length_toList, hinL]; rfl
      omega
    | cons in1 r1 => cases r1 with
      | cons _ _ =>
        have : b.inputs.size ≥ 3 := by rw [← Array.length_toList, hinL]; simp
        omega
      | nil =>
        have hget0 : b.inputs[0]? = some in0 := by rw [← Array.getElem?_toList, hinL]; rfl
        have hget1 : b.inputs[1]? = some in1 := by rw [← Array.getElem?_toList, hinL]; rfl
        have h0 := hinps 0 (by decide); have h1 := hinps 1 (by decide)
        rw [hget0, hvi0] at h0; rw [hget1] at h1
        rcases in0 with ⟨ik0, it0⟩
        cases ik0 <;> try (simp at h0; done)
        rename_i idx0 sp0 sc0
        cases sp0 <;> try (simp at h0; done)
        cases sc0 <;> try (simp at h0; done)
        cases it0 with
        | root _ => simp only [Bool.and_eq_true] at h0; cases h0.1.1.1.2
        | value iv0 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        obtain ⟨⟨⟨⟨hidx0, hiv0⟩, _⟩, _⟩, _⟩ := h0
        subst idx0; have hiv0' : iv0 = 0 := inputTarget_value_eq hiv0; subst hiv0'
        cases hvi1 : b.values[1]? with
        | none => rw [hvi1] at h1; simp at h1
        | some vi1 =>
          rw [hvi1] at h1; dsimp only at h1
          rcases in1 with ⟨ik1, it1⟩
          cases ik1 <;> try (simp at h1; done)
          rename_i idx1 sp1 sc1
          cases sp1 <;> try (simp at h1; done)
          cases sc1 <;> try (simp at h1; done)
          cases it1 with
          | root _ => simp only [Bool.and_eq_true] at h1; cases h1.1.1.1.2
          | value iv1 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          obtain ⟨⟨⟨⟨hidx1, hiv1⟩, _⟩, hty1Some⟩, hncap1⟩ := h1
          subst idx1; have hiv1' : iv1 = 1 := inputTarget_value_eq hiv1; subst hiv1'
          have hncap1' : capTy P vi1.ty = false := by
            simpa [List.contains, List.elem, show (1 == 0) = false from rfl] using hncap1
          have hmat1 : (materialize P vi1.ty (.int n1) : InterpM Fe.EVM.Env World Value) = pure (.int n1) :=
            materialize_nonCap hty1Some hncap1'
          have hfrSz : frInit.env.size = b.values.size := by simp [frInit, frame0]
          have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
            simp [Frame.valueTy, frInit, frame0, hvi0, expectSome_some]
          have hdef0 : ∀ w0, (frInit.define 0 w0 : InterpM Fe.EVM.Env World Frame) = pure (frInit.setVal 0 w0) :=
            fun _ => define_eq (by rw [hfrSz]; exact Nat.lt_of_lt_of_le (by decide) hvsz)
          have hvt1 : ∀ w0, ((frInit.setVal 0 w0).valueTy 1 : InterpM Fe.EVM.Env World TypeId) = pure vi1.ty :=
            fun _ => by simp [Frame.valueTy, Frame.setVal, frInit, frame0, hvi1, expectSome_some]
          have hdef1 : ∀ w0, ((frInit.setVal 0 w0).define 1 (.int n1) : InterpM Fe.EVM.Env World Frame) =
              pure ((frInit.setVal 0 w0).setVal 1 (.int n1)) :=
            fun _ => define_eq (by simp [Frame.setVal, hfrSz]; exact Nat.lt_of_lt_of_le (by decide) hvsz)
          have hszA : ∀ a : Value, (#[a, .int n1] : Array Value).size = 2 := fun _ => rfl
          have ha0 : ∀ a : Value, (#[a, .int n1] : Array Value)[0]? = some a := fun _ => rfl
          have ha1 : ∀ a : Value, (#[a, .int n1] : Array Value)[1]? = some (.int n1) := fun _ => rfl
          cases v0 with
          | ref r0 =>
            have hmat0 : (materialize P vi0.ty (.ref r0) : InterpM Fe.EVM.Env World Value) = pure (.ref r0) := by
              unfold materialize; simp [typeInfo, hti0, htk0]
            unfold EnterOk
            simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, hszA, bne_self_eq_false,
              Bool.false_eq_true, ↓reduceIte, hroots, Array.mapM_empty, hfrInit, hfl,
              ← Array.foldlM_toList, hinL, List.foldlM_cons, List.foldlM_nil, ha0, hvt0]
            cases r0 with
            | host sp _ _ => cases sp <;> (simp only [hmat0, pure_bind, hdef0, ha1, expectSome_some, hvt1, hmat1, hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl)
            | _ => simp only [hmat0, pure_bind, hdef0, ha1, expectSome_some, hvt1, hmat1, hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl
          | _ =>
            dsimp only
            unfold EnterOk
            have hmat0 : ∀ (v : Value), (∀ r, v ≠ .ref r) →
                (materialize P vi0.ty v : InterpM Fe.EVM.Env World Value) =
                  (do let cid ← newCell tgt0 (some v); pure (.ref (.cell cid []))) := fun v hnr => by
              cases v with
              | ref r => exact absurd rfl (hnr r)
              | _ => unfold materialize; simp [typeInfo, hti0, htk0]
            simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, hszA, bne_self_eq_false,
              Bool.false_eq_true, ↓reduceIte, hroots, Array.mapM_empty, hfrInit, hfl,
              ← Array.foldlM_toList, hinL, List.foldlM_cons, List.foldlM_nil, ha0, hvt0]
            rw [hmat0 _ (fun _ h => by cases h)]
            simp only [bind_assoc, pure_bind, hdef0, ha1, expectSome_some, hvt1]
            have hnc : ∀ (v : Value), ((newCell tgt0 (some v) : InterpM Fe.EVM.Env World Nat).run s).run.exec I w =
                some (.ok (.ok (s.cells.size, { s with cells := s.cells.push (some v), tys := s.tys.push tgt0 }), w)) :=
              fun _ => rfl
            simp only [hmat1, pure_bind, hdef1, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hnc,
              StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl

private theorem enterSimpleBody3_eff_cap0 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {v0 : Value} {n1 n2 : Nat} {effects : Array (Nat × Ref)}
    {vi0 : ValueInfo} {ti0 : TypeInfo} {ck0 : CapabilityKind} {tgt0 : TypeId}
    {s : InterpState} {w : World}
    (hfn : bodyOf P fid = some b) (hsb : simpleBody P b 3 [0] = true)
    (hvi0 : b.values[0]? = some vi0) (hti0 : P.types[vi0.ty]? = some ti0)
    (htk0 : ti0.kind = .capability ck0 tgt0) :
    match v0 with
    | .ref r =>
      EnterOk P host I fid #[.ref r, .int n1, .int n2] effects s w
        ((((frame0 fid b #[] s.cells.size).setVal 0 (.ref r)).setVal 1 (.int n1)).setVal 2 (.int n2)) s w
    | _ =>
      let s0 : InterpState := { s with cells := s.cells.push (some v0), tys := s.tys.push tgt0 }
      EnterOk P host I fid #[v0, .int n1, .int n2] effects s w
        ((((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell s.cells.size []))).setVal 1 (.int n1)).setVal 2 (.int n2)) s0 w := by
  obtain ⟨fn, o, p, d, r, hf, hk⟩ := bodyOf_func_kind hfn
  unfold simpleBody at hsb
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, and_assoc] at hsb
  obtain ⟨hent, hpc, hroots, hisz, hnf, hvsz, hinps⟩ := hsb
  have hrootsL : b.roots.toList = [] := by simp [hroots]
  let frInit := frame0 fid b #[] s.cells.size
  have hfrInit : Frame.mk fid b b.entry 0 (Array.replicate b.values.size none) #[] #[] none #[] []
      ((b.drops.map (·.flags)).getD #[]) = frInit := by
    simp [frInit, frame0, rootsFrom, hrootsL]
  have hfl : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
    applyFlags_eq (fr := frInit) (simpleNoFlags_noFlags hnf) _
  cases hinL : b.inputs.toList with
  | nil =>
    have : b.inputs.size = 0 := by rw [← Array.length_toList, hinL]; rfl
    omega
  | cons in0 r0 => cases r0 with
    | nil =>
      have : b.inputs.size = 1 := by rw [← Array.length_toList, hinL]; rfl
      omega
    | cons in1 r1 => cases r1 with
      | nil =>
        have : b.inputs.size = 2 := by rw [← Array.length_toList, hinL]; rfl
        omega
      | cons in2 r2 => cases r2 with
        | cons _ _ =>
          have : b.inputs.size ≥ 4 := by rw [← Array.length_toList, hinL]; simp
          omega
        | nil =>
          have hget0 : b.inputs[0]? = some in0 := by rw [← Array.getElem?_toList, hinL]; rfl
          have hget1 : b.inputs[1]? = some in1 := by rw [← Array.getElem?_toList, hinL]; rfl
          have hget2 : b.inputs[2]? = some in2 := by rw [← Array.getElem?_toList, hinL]; rfl
          have h0 := hinps 0 (by decide); have h1 := hinps 1 (by decide); have h2 := hinps 2 (by decide)
          rw [hget0, hvi0] at h0; rw [hget1] at h1; rw [hget2] at h2
          rcases in0 with ⟨ik0, it0⟩
          cases ik0 <;> try (simp at h0; done)
          rename_i idx0 sp0 sc0
          cases sp0 <;> try (simp at h0; done)
          cases sc0 <;> try (simp at h0; done)
          cases it0 with
          | root _ => simp only [Bool.and_eq_true] at h0; cases h0.1.1.1.2
          | value iv0 =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h0
          obtain ⟨⟨⟨⟨hidx0, hiv0⟩, _⟩, _⟩, _⟩ := h0
          subst idx0; have hiv0' : iv0 = 0 := inputTarget_value_eq hiv0; subst hiv0'
          cases hvi1 : b.values[1]? with
          | none => rw [hvi1] at h1; simp at h1
          | some vi1 =>
            rw [hvi1] at h1; dsimp only at h1
            rcases in1 with ⟨ik1, it1⟩
            cases ik1 <;> try (simp at h1; done)
            rename_i idx1 sp1 sc1
            cases sp1 <;> try (simp at h1; done)
            cases sc1 <;> try (simp at h1; done)
            cases it1 with
            | root _ => simp only [Bool.and_eq_true] at h1; cases h1.1.1.1.2
            | value iv1 =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            obtain ⟨⟨⟨⟨hidx1, hiv1⟩, _⟩, hty1Some⟩, hncap1⟩ := h1
            subst idx1; have hiv1' : iv1 = 1 := inputTarget_value_eq hiv1; subst hiv1'
            cases hvi2 : b.values[2]? with
            | none => rw [hvi2] at h2; simp at h2
            | some vi2 =>
              rw [hvi2] at h2; dsimp only at h2
              rcases in2 with ⟨ik2, it2⟩
              cases ik2 <;> try (simp at h2; done)
              rename_i idx2 sp2 sc2
              cases sp2 <;> try (simp at h2; done)
              cases sc2 <;> try (simp at h2; done)
              cases it2 with
              | root _ => simp only [Bool.and_eq_true] at h2; cases h2.1.1.1.2
              | value iv2 =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h2
              obtain ⟨⟨⟨⟨hidx2, hiv2⟩, _⟩, hty2Some⟩, hncap2⟩ := h2
              subst idx2; have hiv2' : iv2 = 2 := inputTarget_value_eq hiv2; subst hiv2'
              have hncap1' : capTy P vi1.ty = false := by
                simpa [List.contains, List.elem, show (1 == 0) = false from rfl] using hncap1
              have hncap2' : capTy P vi2.ty = false := by
                simpa [List.contains, List.elem, show (2 == 0) = false from rfl] using hncap2
              have hmat1 : (materialize P vi1.ty (.int n1) : InterpM Fe.EVM.Env World Value) = pure (.int n1) :=
                materialize_nonCap hty1Some hncap1'
              have hmat2 : (materialize P vi2.ty (.int n2) : InterpM Fe.EVM.Env World Value) = pure (.int n2) :=
                materialize_nonCap hty2Some hncap2'
              have hfrSz : frInit.env.size = b.values.size := by simp [frInit, frame0]
              have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
                simp [Frame.valueTy, frInit, frame0, hvi0, expectSome_some]
              have hdef0 : ∀ w0, (frInit.define 0 w0 : InterpM Fe.EVM.Env World Frame) = pure (frInit.setVal 0 w0) :=
                fun _ => define_eq (by rw [hfrSz]; exact Nat.lt_of_lt_of_le (by decide) hvsz)
              have hvt1 : ∀ w0, ((frInit.setVal 0 w0).valueTy 1 : InterpM Fe.EVM.Env World TypeId) = pure vi1.ty :=
                fun _ => by simp [Frame.valueTy, Frame.setVal, frInit, frame0, hvi1, expectSome_some]
              have hdef1 : ∀ w0, ((frInit.setVal 0 w0).define 1 (.int n1) : InterpM Fe.EVM.Env World Frame) =
                  pure ((frInit.setVal 0 w0).setVal 1 (.int n1)) :=
                fun _ => define_eq (by simp [Frame.setVal, hfrSz]; exact Nat.lt_of_lt_of_le (by decide) hvsz)
              have hvt2 : ∀ w0, (((frInit.setVal 0 w0).setVal 1 (.int n1)).valueTy 2 : InterpM Fe.EVM.Env World TypeId) = pure vi2.ty :=
                fun _ => by simp [Frame.valueTy, Frame.setVal, frInit, frame0, hvi2, expectSome_some]
              have hdef2 : ∀ w0, (((frInit.setVal 0 w0).setVal 1 (.int n1)).define 2 (.int n2) : InterpM Fe.EVM.Env World Frame) =
                  pure (((frInit.setVal 0 w0).setVal 1 (.int n1)).setVal 2 (.int n2)) :=
                fun _ => define_eq (by simp [Frame.setVal, hfrSz]; exact Nat.lt_of_lt_of_le (by decide) hvsz)
              have hszA : ∀ a : Value, (#[a, .int n1, .int n2] : Array Value).size = 3 := fun _ => rfl
              have ha0 : ∀ a : Value, (#[a, .int n1, .int n2] : Array Value)[0]? = some a := fun _ => rfl
              have ha1 : ∀ a : Value, (#[a, .int n1, .int n2] : Array Value)[1]? = some (.int n1) := fun _ => rfl
              have ha2 : ∀ a : Value, (#[a, .int n1, .int n2] : Array Value)[2]? = some (.int n2) := fun _ => rfl
              cases v0 with
              | ref r0 =>
                have hmat0 : (materialize P vi0.ty (.ref r0) : InterpM Fe.EVM.Env World Value) = pure (.ref r0) := by
                  unfold materialize; simp [typeInfo, hti0, htk0]
                unfold EnterOk
                simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, hszA, bne_self_eq_false,
                  Bool.false_eq_true, ↓reduceIte, hroots, Array.mapM_empty, hfrInit, hfl,
                  ← Array.foldlM_toList, hinL, List.foldlM_cons, List.foldlM_nil, ha0, hvt0]
                cases r0 with
                | host sp _ _ => cases sp <;> (simp only [hmat0, pure_bind, hdef0, ha1, expectSome_some, hvt1, hmat1, hdef1, ha2, hvt2, hmat2, hdef2, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl)
                | _ => simp only [hmat0, pure_bind, hdef0, ha1, expectSome_some, hvt1, hmat1, hdef1, ha2, hvt2, hmat2, hdef2, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl
              | _ =>
                dsimp only
                unfold EnterOk
                have hmat0 : ∀ (v : Value), (∀ r, v ≠ .ref r) →
                    (materialize P vi0.ty v : InterpM Fe.EVM.Env World Value) =
                      (do let cid ← newCell tgt0 (some v); pure (.ref (.cell cid []))) := fun v hnr => by
                  cases v with
                  | ref r => exact absurd rfl (hnr r)
                  | _ => unfold materialize; simp [typeInfo, hti0, htk0]
                simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, hszA, bne_self_eq_false,
                  Bool.false_eq_true, ↓reduceIte, hroots, Array.mapM_empty, hfrInit, hfl,
                  ← Array.foldlM_toList, hinL, List.foldlM_cons, List.foldlM_nil, ha0, hvt0]
                rw [hmat0 _ (fun _ h => by cases h)]
                simp only [bind_assoc, pure_bind, hdef0, ha1, expectSome_some, hvt1]
                have hnc : ∀ (v : Value), ((newCell tgt0 (some v) : InterpM Fe.EVM.Env World Nat).run s).run.exec I w =
                    some (.ok (.ok (s.cells.size, { s with cells := s.cells.push (some v), tys := s.tys.push tgt0 }), w)) :=
                  fun _ => rfl
                simp only [hmat1, pure_bind, hdef1, ha2, expectSome_some, hvt2, hmat2, hdef2,
                  StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hnc,
                  StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl

/-- Soundness for `core::abi::{Bytes,DynString}::decode_from[_bounded]<CallData>` (`bytesDecodeRecOk`). -/
theorem bytesDecodeRec_sound {B : Budgets} {P : Program} {S : HSection} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {r : FnRec} {fid : FuncId}
    {args : Array Value} {effects : Array (Nat × Ref)} {vs : List Fe.Sonatina.H.Val}
    {rest : List Frame} {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : bytesDecodeRecOk B P S.module r = true) (hfid : r.func? = some fid)
    (hbd : budgetOf B r.symbol > 0 → G.req0 + G.spent + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget)
    (ha : ArgsRelB G s r args effects vs) (hrel : StRel G s w st)
    (hrun : ExecFunc S I r.symbol vs st o) :
    (∀ vals hs', o = .ret vals hs' → ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → QuietB rest → ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧
        OutMatches out e) := by
  have hbud64 : 2 ^ 64 ≤ budgetOf B r.symbol := bytesDecodeRecOk_budget hok
  have hbudPos : 0 < budgetOf B r.symbol := Nat.lt_of_lt_of_le (by decide) hbud64
  have hbudSt : st.heapReq + 2 ^ 64 < Fe.Sonatina.H.heapBudget := by
    have h1 := hbd hbudPos; have h2 := hrel.req; omega
  -- Helper to extract `base < 2^256` and `c0/path0/x0/s0` from CallData InputRelB
  have unpackCallData : ∀ (a0 : Value) (hv0 : Fe.Sonatina.H.Val) (b : Body) (vi0 : ValueInfo)
      (ti0 : TypeInfo) (ck0 : CapabilityKind) (tgt0 : TypeId),
      (ValRel G s (.snap (.agg (.cons (.word 256 false) .nil))) a0 (some hv0) ∨
        ((∀ r, a0 ≠ .ref r) ∧ ValRel G s (.agg (.cons (.word 256 false) .nil)) a0 (some hv0))) →
      ∃ (base : Nat) (s0 : InterpState) (c0 : Nat) (path0 : List CellStep) (x0 : Value),
        base < 2 ^ 256 ∧ hv0 = .agg [.int 256 base] ∧
        s0.cells[c0]? = some (some x0) ∧ x0.get path0 = .ok (.agg #[.int base]) ∧
        CellsKeep s.cells.size s s0 G G ∧ StRel G s0 w st ∧
        (match a0 with
         | .ref r0 => s0 = s ∧ r0 = .cell c0 path0
         | _ => s0 = { s with cells := s.cells.push (some a0), tys := s.tys.push tgt0 } ∧
                c0 = s.cells.size ∧ path0 = []) := by
    intro a0 hv0 b vi0 ti0 ck0 tgt0 hvr0
    have unpackAgg : ∀ v0, ValRel G s (.agg (.cons (.word 256 false) .nil)) v0 (some hv0) →
        ∃ base : Nat, base < 2 ^ 256 ∧ v0 = .agg #[.int base] ∧ hv0 = .agg [.int 256 base] := by
      intro v0 hvAgg
      cases v0 with
      | agg xs =>
        cases hv0 with
        | agg hs =>
          unfold ValRel at hvAgg
          cases hxs : xs.toList with
          | nil => rw [hxs] at hvAgg; simp [FieldsRel] at hvAgg
          | cons f0 r1 => cases r1 with
            | cons _ _ =>
              rw [hxs] at hvAgg
              cases hs with
              | nil => simp [FieldsRel] at hvAgg
              | cons _ hr => cases hr <;> simp [FieldsRel] at hvAgg
            | nil =>
              cases hs with
              | nil => rw [hxs] at hvAgg; simp [FieldsRel] at hvAgg
              | cons h0 hr1 => cases hr1 with
                | cons _ _ => rw [hxs] at hvAgg; simp [FieldsRel] at hvAgg
                | nil =>
                  rw [hxs] at hvAgg
                  have hxsEq : xs = #[f0] := Array.toList_inj.mp (by simpa using hxs)
                  subst hxsEq
                  unfold FieldsRel at hvAgg
                  obtain ⟨hf0, _⟩ := hvAgg
                  cases f0 with
                  | int baseI =>
                    cases h0 with
                    | int bits base =>
                      obtain ⟨rfl, hpat, _, hfits⟩ := hf0
                      have hpow : (0 : Int) < (2 ^ 256 : Nat) :=
                        Int.natCast_pos.mpr (Nat.pow_pos (a := 2) (n := 256) Nat.zero_lt_two)
                      have hbaseLt : base < 2 ^ 256 := by
                        rw [hpat]; unfold Sem.IntTy.pattern
                        exact (Int.toNat_lt (Int.emod_nonneg _ (ne_of_gt hpow))).mpr (Int.emod_lt_of_pos _ hpow)
                      have hbaseEq : baseI = (base : Int) := by
                        simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, decide_eq_true_eq] at hfits
                        have hlo : (0 : Int) ≤ baseI := hfits.1
                        have hhi : baseI < ((2 ^ 256 : Nat) : Int) := by have h2 := hfits.2; omega
                        rw [hpat]; simp only [Sem.IntTy.pattern]
                        rw [Int.emod_eq_of_lt hlo hhi]; omega
                      subst hbaseEq
                      exact ⟨base, hbaseLt, rfl, rfl⟩
                    | _ => simp [ValRel] at hf0
                  | _ => cases h0 <;> simp [ValRel] at hf0
        | _ => simp [ValRel] at hvAgg
      | _ => cases hv0 <;> simp [ValRel] at hvAgg
    rcases hvr0 with hsnap | ⟨hnref, hown⟩
    · cases a0 with
      | ref r0 =>
        cases r0 with
        | cell c0 path0 =>
          obtain ⟨_, x0, v0, hc0, hget0, hvAgg⟩ := hsnap
          obtain ⟨base, hbaseLt, rfl, rfl⟩ := unpackAgg v0 hvAgg
          exact ⟨base, s, c0, path0, x0, hbaseLt, rfl, hc0, hget0, CellsKeep.refl _ _ _, hrel, rfl, rfl⟩
        | _ => simp [ValRel] at hsnap
      | _ => simp [ValRel] at hsnap
    · obtain ⟨base, hbaseLt, rfl, rfl⟩ := unpackAgg a0 hown
      let s0 : InterpState := { s with cells := s.cells.push (some (.agg #[.int base])), tys := s.tys.push tgt0 }
      exact ⟨base, s0, s.cells.size, [], .agg #[.int base], hbaseLt, rfl, by simp [s0], rfl,
        cellsKeep_pushCell_some (Nat.le_refl _), stRel_pushCell_fresh hrel, rfl, rfl, rfl⟩
  -- Helper to extract `n < 2^256` from u256 ValRel
  have unpackU256 : ∀ (a : Value) (hv : Fe.Sonatina.H.Val), ValRel G s (.word 256 false) a (some hv) →
      ∃ n : Nat, n < 2 ^ 256 ∧ a = .int n ∧ hv = .int 256 n := by
    intro a hv hvr
    cases a with
    | int nI =>
      cases hv with
      | int bits n =>
        obtain ⟨rfl, hpat, _, hfits⟩ := hvr
        have hpow : (0 : Int) < (2 ^ 256 : Nat) :=
          Int.natCast_pos.mpr (Nat.pow_pos (a := 2) (n := 256) Nat.zero_lt_two)
        have hnLt : n < 2 ^ 256 := by
          rw [hpat]; unfold Sem.IntTy.pattern
          exact (Int.toNat_lt (Int.emod_nonneg _ (ne_of_gt hpow))).mpr (Int.emod_lt_of_pos _ hpow)
        have hnEq : nI = (n : Int) := by
          simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, decide_eq_true_eq] at hfits
          have hlo : (0 : Int) ≤ nI := hfits.1
          have hhi : nI < ((2 ^ 256 : Nat) : Int) := by have h2 := hfits.2; omega
          rw [hpat]; simp only [Sem.IntTy.pattern]
          rw [Int.emod_eq_of_lt hlo hhi]; omega
        subst hnEq; exact ⟨n, hnLt, rfl, rfl⟩
      | _ => simp [ValRel] at hvr
    | _ => cases hv <;> simp [ValRel] at hvr
  unfold bytesDecodeRecOk at hok; simp only [Bool.and_eq_true] at hok
  obtain ⟨-, hmatch⟩ := hok
  generalize horig : r.origin = orig at hmatch; generalize hparams : r.params = ps at hmatch; generalize hret : r.ret = rt at hmatch
  split at hmatch
  · -- Case 1: 3-arg `decode_from_bounded`
    rename_i fid'
    have hfidEq : fid = fid' := by simp [FnRec.func?, horig] at hfid; exact hfid.symm
    subst hfidEq
    obtain ⟨hszA, hszV, hinRel, _⟩ := ha
    have harity : r.arity = 3 := by simp [FnRec.arity, horig]
    rw [harity] at hszA; rw [hparams] at hszV
    cases vs with
    | nil => simp at hszV
    | cons hv0 vr1 => cases vr1 with
      | nil => simp at hszV
      | cons hv1 vr2 => cases vr2 with
        | nil => simp at hszV
        | cons hv2 vr3 => cases vr3 with
          | cons _ _ => simp at hszV
          | nil =>
            have hin0 := hinRel 0 _ hv0 (by rw [hparams]; rfl) rfl
            have hin1 := hinRel 1 _ hv1 (by rw [hparams]; rfl) rfl
            have hin2 := hinRel 2 _ hv2 (by rw [hparams]; rfl) rfl
            simp only [InputRelB] at hin0 hin1 hin2
            obtain ⟨a0, ha0, hvr0⟩ := hin0
            obtain ⟨a1, ha1, hvr1⟩ := hin1
            obtain ⟨a2, ha2, hvr2⟩ := hin2
            have hargsEq : args = #[a0, a1, a2] := by
              cases hL : args.toList with
              | nil =>
                have : args.size = 0 := by rw [← Array.length_toList, hL]; rfl
                omega
              | cons x0 r1 => cases r1 with
                | nil =>
                  have : args.size = 1 := by rw [← Array.length_toList, hL]; rfl
                  omega
                | cons x1 r2 => cases r2 with
                  | nil =>
                    have : args.size = 2 := by rw [← Array.length_toList, hL]; rfl
                    omega
                  | cons x2 r3 => cases r3 with
                    | cons _ _ =>
                      have : args.size ≥ 4 := by rw [← Array.length_toList, hL]; simp
                      omega
                    | nil =>
                      have ha' : args = #[x0, x1, x2] := Array.toList_inj.mp (by simpa using hL)
                      subst ha'; simp at ha0 ha1 ha2; subst ha0; subst ha1; subst ha2; rfl
            subst hargsEq
            obtain ⟨pos, hposLt, rfl, rfl⟩ := unpackU256 a1 hv1 hvr1
            obtain ⟨inLen, hinLenLt, rfl, rfl⟩ := unpackU256 a2 hv2 hvr2
            unfold decodeFromBoundedOk at hmatch
            cases hf : S.module.func? r.symbol with
            | none => rw [hf] at hmatch; cases hmatch
            | some f =>
              cases hb : bodyOf P fid with
              | none => rw [hf, hb] at hmatch; cases hmatch
              | some b =>
                rw [hf, hb] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hmatch
                obtain ⟨hsb, _, hcap0Ok, hrest⟩ := hmatch
                cases hvi0 : b.values[0]? with
                | none => rw [hvi0] at hcap0Ok; cases hcap0Ok
                | some vi0 =>
                  rw [hvi0] at hcap0Ok; dsimp only at hcap0Ok
                  cases hti0 : P.types[vi0.ty]? with
                  | none => rw [hti0] at hcap0Ok; cases hcap0Ok
                  | some ti0 =>
                    rw [hti0] at hcap0Ok; dsimp only at hcap0Ok
                    cases htk0 : ti0.kind with
                    | capability ck0 tgt0 =>
                      generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest
                      split at hrest; swap; · cases hrest
                      rename_i p0 t0 p1 p2 b0 nb0
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Array.isEmpty_iff, and_assoc] at hrest
                      obtain ⟨_, hndP, hb0p, hb0b, _, hrest⟩ := hrest
                      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hndP
                      obtain ⟨⟨h01, h02⟩, h12, _⟩ := hndP
                      cases ht0 : b0.term with
                      | base bt0 =>
                        cases bt0 with
                        | jump bid1 =>
                          rw [ht0] at hrest; dsimp only at hrest
                          cases hb1 : f.block? bid1 with
                          | none => rw [hb1] at hrest; cases hrest
                          | some b1 =>
                            rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
                            obtain ⟨hb1p, hb1s⟩ := hrest
                            split at hb1s; swap; · cases hb1s
                            rename_i vCop _ gCopU p0a p1a p2a vPtr vCop1 vLen vCop2 vUsize gW2UU vLen1
                                vEnc vCop3 vOut _ gFvU vPtr1 vUsize1 vEnc1 vOut'
                                st0 nCop0 sp0 gCopN aCop eCop s1 nCop fCop s2 nPtr pPtr pthPtr
                                s3 nLen pLen pthLen s4 nUsize sp4 gW2UN aW2U eW2U
                                s5 nEnc pEnc pthEnc s6 nOut sp6 gFvN aFv eFv ro h1b h1t hns0 hnt0
                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hb1s
                            obtain ⟨rfl, rfl, rfl, hndU, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                hnCop0Lt, hnCopLt, hnPtrLt, hnLenLt, hnUsizeLt, hnEncLt, hnOutLt, hndN,
                                hcopOk, haCop, hfCop, hpPtr, hpthPtr, hpLen, hpthLen, hw2uOk, haW2U,
                                hpEnc, hpthEnc, hfvOk, haFv, hro⟩ := hb1s
                            simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hndU hndN
                            obtain ⟨base, s0, c0, path0, x0, hbaseLt, rfl, hc0, hget0, hck0, hrel0, ha0Case⟩ :=
                              unpackCallData a0 hv0 b vi0 ti0 ck0 tgt0 hvr0
                            have hent : EnterOk P (specHost regionLen creations) I fid #[a0, .int pos, .int inLen] effects s w
                                ((((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell c0 path0))).setVal 1 (.int pos)).setVal 2 (.int inLen)) s0 w := by
                              have he := enterSimpleBody3_eff_cap0 (host := specHost regionLen creations) (I := I)
                                (v0 := a0) (n1 := pos) (n2 := inLen) (effects := effects) (s := s) (w := w)
                                hb hsb hvi0 hti0 htk0
                              cases a0 with
                              | ref r0 =>
                                obtain ⟨rfl, rfl⟩ := ha0Case
                                exact he
                              | word _ | item | bool _ | int _ | ptr _ | agg _ | variant _ _ =>
                                obtain ⟨rfl, rfl, rfl⟩ := ha0Case
                                exact he
                            -- U prefix
                            obtain ⟨env0, hp0, hp1U, hp2U, hblks0⟩ := execFunc_enter_3 hf hp h01 h02 h12 hb0 hrun
                            obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
                            rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
                            have hblks1 := hblocks_jump_next_ds ht0 hres0
                            obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                            rw [h1b] at hbm1
                            obtain ⟨oCop, hccop, hcontCop⟩ := hbody_call_out_ds (vs := [.agg [.int 256 base], .int 256 pos, .int 256 inLen]) hbm1 (by simp [evalOp, hp0, hp1U, hp2U])
                            -- N frame0
                            have hnf := simpleBody_noFlags hsb
                            have hent0 := simpleBody_entry hsb
                            have hvalLe := simpleBody_valLe hsb
                            let fr0 := (((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell c0 path0))).setVal 1 (.int pos)).setVal 2 (.int inLen)
                            have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
                            have hSt0 : ∀ (k : Nat) st_k, (([⟨st0, .define nCop0 (.call sp0 gCopN aCop eCop)⟩,
                                ⟨s1, .define nCop (.forward fCop)⟩, ⟨s2, .define nPtr (.projectValue pPtr pthPtr)⟩,
                                ⟨s3, .define nLen (.projectValue pLen pthLen)⟩, ⟨s4, .define nUsize (.call sp4 gW2UN aW2U eW2U)⟩,
                                ⟨s5, .define nEnc (.projectValue pEnc pthEnc)⟩, ⟨s6, .define nOut (.call sp6 gFvN aFv eFv)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb0.statements[k]? = some st_k := by
                              intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
                            obtain ⟨heCop, hmaCop⟩ := mapM_args_3_ds (fr := fr0) haCop
                              (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                              (by simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
                              (by simp [fr0, Frame.setVal, frame0, show 2 < b.values.size by omega]; rfl)
                            subst heCop
                            have hcopBody : (nBodyOf P gCopN).isSome = true := by
                              unfold copyDynPayloadWithInputLenOk at hcopOk
                              cases hbc : bodyOf P gCopN with | none => cases hfu : S.module.func? gCopU <;> simp [hbc, hfu] at hcopOk | some _ => exact bodyOf_nBodyOf_isSome hbc
                            rcases copyDynPayloadWithInputLen_sound (regionLen := regionLen) (creations := creations)
                                (rest := { fr0 with work := [], pending := some ⟨.define nCop0, #[]⟩ } :: rest)
                                hcopOk hrel0 hbudSt hc0 hget0 hbaseLt hposLt hinLenLt hccop with
                              ⟨G', w', st', e, len, hlenMax, henc64, heMem, heLen, hGle, hobjs, hsp, hrel', hwr', hccopU, hccopN⟩ | ⟨hccopU, hccopEx⟩
                            · -- Success branch
                              subst hccopU
                              let enc := 32 + ((len + 31) / 32) * 32
                              have hlenLt : len < 2 ^ 256 := by unfold maxDynLen at hlenMax; omega
                              have hencLt : enc < 2 ^ 256 := by omega
                              obtain ⟨env1, hbv1, hbm1_1⟩ := hcontCop
                              have he1 := bindVals_one_eq hbv1; subst he1
                              obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1 (by simp [stepInst, evalOp]; exact ⟨rfl, rfl⟩)
                              have he2 := bindVals_one_eq hbv2; subst he2
                              obtain ⟨env3, hbv3, hbm1_3⟩ := hbody_step_ok_ds hbm1_2 (by
                                simp only [stepInst, evalOp]
                                rw [insert_ne (Ne.symm hndU.1.1), Std.TreeMap.getElem?_insert_self]
                                rfl)
                              have he3 := bindVals_one_eq hbv3; subst he3
                              obtain ⟨oW2U, hcw2u, hcontW2U⟩ := hbody_call_out_ds (vs := [.int 256 len]) hbm1_3 (by simp [evalOp])
                              -- N steps 0..4
                              have hnst0 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                                ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩
                                hmaCop hcopBody (by rw [h0sz]; exact hnCop0Lt) (by simp [fr0, frame0]) hccopN
                              let fr1 := (fr0.setVal nCop0 (.agg #[.ptr e.addr, .int len, .int enc])).succ
                              have hnst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := fr1) (blk := nb0) (rest := rest) (s := s0) (w := w')
                                ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩
                                (by rw [hfCop]; exact succ_setVal_env_self (by rw [h0sz]; exact hnCop0Lt))
                                (by simp [fr1, h0sz, hnCopLt])
                              let fr2 := (fr1.setVal nCop (.agg #[.ptr e.addr, .int len, .int enc])).succ
                              have hpthPtr' := stepArr_field_eq hpthPtr; subst hpthPtr'
                              have hpthLen' := stepArr_field_eq hpthLen; subst hpthLen'
                              have hpthEnc' := stepArr_field_eq hpthEnc; subst hpthEnc'
                              have hnst2 := step_define_projectField (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := fr2) (blk := nb0) (rest := rest) (s := s0) (w := w')
                                ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩
                                (by rw [hpPtr]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnCopLt])) rfl
                                (by simp [fr2, fr1, h0sz, hnPtrLt])
                              let fr3 := (fr2.setVal nPtr (.ptr e.addr)).succ
                              have hnst3 := step_define_projectField (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := fr3) (blk := nb0) (rest := rest) (s := s0) (w := w')
                                ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 3 _ rfl, rfl⟩
                                (by rw [hpLen]; simp only [fr3, succ_setVal_env_ne hndN.2.1.1]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnCopLt])) rfl
                                (by simp [fr3, fr2, fr1, h0sz, hnLenLt])
                              let fr4 := (fr3.setVal nLen (.int len)).succ
                              obtain ⟨heW2U, hmaW2U⟩ := mapM_args_1_ds (fr := fr4) haW2U
                                (by exact succ_setVal_env_self (by simp [fr3, fr2, fr1, h0sz, hnLenLt]))
                              subst heW2U
                              have hw2uBody : (nBodyOf P gW2UN).isSome = true := by
                                unfold wordToUsizeOk at hw2uOk; simp only [Bool.and_eq_true] at hw2uOk
                                cases hbw : bodyOf P gW2UN with | none => simp [hbw] at hw2uOk | some _ => exact bodyOf_nBodyOf_isSome hbw
                              obtain ⟨hcw2uU, hcw2uN⟩ := wordToUsize_sound (regionLen := regionLen) (creations := creations)
                                (rest := { fr4 with work := [], pending := some ⟨.define nUsize, #[]⟩ } :: rest)
                                (s := s0) (w := w') hw2uOk hlenLt hcw2u
                              subst hcw2uU
                              obtain ⟨env4, hbv4, hbm1_4⟩ := hcontW2U
                              have he4 := bindVals_one_eq hbv4; subst he4
                              obtain ⟨env5, hbv5, hbm1_5⟩ := hbody_step_ok_ds hbm1_4 (by
                                simp only [stepInst, evalOp]
                                rw [insert_ne (Ne.symm hndU.1.2.2.1), insert_ne (Ne.symm hndU.1.2.1),
                                  insert_ne (Ne.symm hndU.1.1), Std.TreeMap.getElem?_insert_self]
                                rfl)
                              have he5 := bindVals_one_eq hbv5; subst he5
                              obtain ⟨oFv, hcfv, hcontFv⟩ := hbody_call_out_ds (vs := [.ptr e.block 0, .int 256 len, .int 256 enc]) hbm1_5 (by
                                simp only [List.mapM_cons, List.mapM_nil, evalOp, Option.pure_def]
                                rw [insert_ne (Ne.symm hndU.2.1.2.2.1), insert_ne (Ne.symm hndU.2.1.2.1),
                                  insert_ne (Ne.symm hndU.2.1.1), Std.TreeMap.getElem?_insert_self,
                                  insert_ne (Ne.symm hndU.2.2.2.1.1), Std.TreeMap.getElem?_insert_self,
                                  Std.TreeMap.getElem?_insert_self]
                                rfl)
                              have hnst4 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                                ⟨hnf, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 4 _ rfl, rfl⟩
                                hmaW2U hw2uBody (by simp [fr4, fr3, fr2, fr1, h0sz, hnUsizeLt])
                                (by simp [fr4, fr3, fr2, fr1, fr0, frame0]) hcw2uN
                              let fr5 := (fr4.setVal nUsize (.int len)).succ
                              have hnst5 := step_define_projectField (P := P) (host := specHost regionLen creations) (I := I)
                                (fr := fr5) (blk := nb0) (rest := rest) (s := s0) (w := w')
                                ⟨hnf, by simp [fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 5 _ rfl, rfl⟩
                                (by rw [hpEnc]; simp only [fr5, succ_setVal_env_ne hndN.2.1.2.2.1,
                                    fr4, succ_setVal_env_ne hndN.2.1.2.1,
                                    fr3, succ_setVal_env_ne hndN.2.1.1]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnCopLt])) rfl
                                (by simp [fr5, fr4, fr3, fr2, fr1, h0sz, hnEncLt])
                              let fr6 := (fr5.setVal nEnc (.int enc)).succ
                              obtain ⟨heFv, hmaFv⟩ := mapM_args_3_ds (fr := fr6) haFv
                                (by simp only [fr6, succ_setVal_env_ne hndN.2.2.1.2.2.1,
                                    fr5, succ_setVal_env_ne hndN.2.2.1.2.1,
                                    fr4, succ_setVal_env_ne hndN.2.2.1.1]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnPtrLt]))
                                (by simp only [fr6, succ_setVal_env_ne hndN.2.2.2.2.1.1]; exact succ_setVal_env_self (by simp [fr4, fr3, fr2, fr1, h0sz, hnUsizeLt]))
                                (by exact succ_setVal_env_self (by simp [fr5, fr4, fr3, fr2, fr1, h0sz, hnEncLt]))
                              subst heFv
                              have hfvBody : (nBodyOf P gFvN).isSome = true := by
                                unfold fromValidatedAbiTailOk at hfvOk
                                split at hfvOk
                                · rename_i _ _ _ _ _ _ _ hbn; exact bodyOf_nBodyOf_isSome hbn
                                · cases hfvOk
                              obtain ⟨hcfvU, hcfvN⟩ := fromValidatedAbiTail_sound (regionLen := regionLen) (creations := creations)
                                (rest := { fr6 with work := [], pending := some ⟨.define nOut, #[]⟩ } :: rest)
                                (s := s0) (w := w') (addr := e.addr) hfvOk (by decide) hlenLt hencLt hcfv
                              subst hcfvU
                              obtain ⟨env6, hbv6, hbm1_6⟩ := hcontFv
                              have he6 := bindVals_one_eq hbv6; subst he6
                              have h1eq := hbody_nil_eq hbm1_6; subst h1eq
                              have hoU := hblocks_ret_vals_ds h1t (by simp [evalOp]; rfl) hres1
                              have hnst6 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                                ⟨hnf, by simp [fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 6 _ rfl, rfl⟩
                                hmaFv hfvBody (by simp [fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnOutLt])
                                (by simp [fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0]) hcfvN
                              let fr7 := (fr6.setVal nOut (.agg #[.ptr e.addr, .int len, .int enc])).succ
                              have hretAt : AtReturn fr7 (.agg #[.ptr e.addr, .int len, .int enc]) :=
                                atReturn_some_ds hnf (by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0])
                                  (by rw [← Array.getElem?_toList, hns0]; rfl) hnt0 rfl
                                  (by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0])
                                  (by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0])
                                  (by rw [hro]; exact succ_setVal_env_self (by simp [fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnOutLt]))
                              constructor
                              · intro vals hs' ho
                                rw [hoU] at ho; cases ho
                                have hvalRel : ValRel G' s0 .dynString (.agg #[.ptr e.addr, .int len, .int enc])
                                    (some (.agg [.ptr e.block 0, .int 256 len, .int 256 enc])) := by
                                  unfold ValRel
                                  exact ⟨e.addr, len, enc, e.block, 0, len, enc, e, rfl, rfl, heMem, rfl,
                                    by omega, rfl, rfl, rfl, by omega, hencLt, fun j hj => by simpa using hwr' j hj⟩
                                exact ⟨G', .agg #[.ptr e.addr, .int len, .int enc], s0, w', hGle, by omega,
                                  cellsKeep_trans_objs hck0 hobjs,
                                  ⟨fr0, s0, w, fr7, hent,
                                    hnst0.trans ((Steps.single hnst1).trans ((Steps.single hnst2).trans
                                      ((Steps.single hnst3).trans (hnst4.trans ((Steps.single hnst5).trans hnst6))))), hretAt⟩,
                                  hvalRel, hrel'⟩
                              · intro out ho _; rw [hoU] at ho; cases ho
                            · -- Revert branch
                              subst hccopU; subst hcontCop
                              have hoU := hres1
                              constructor
                              · intro vals hs' ho; rw [hoU] at ho; cases ho
                              · intro out ho _
                                rw [hoU] at ho; cases ho
                                obtain ⟨mE, sE, wE, hstE, hexitE⟩ := steps_call_body_exit (host := specHost regionLen creations) (I := I)
                                  ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩ hmaCop hcopBody hccopEx
                                exact ⟨.revert .empty, .inr ⟨fr0, s0, w, mE, sE, wE, hent, hstE, hexitE⟩, ⟨.revert .empty, rfl, .revert .empty⟩⟩
                        | _ => rw [ht0] at hrest; cases hrest
                      | _ => rw [ht0] at hrest; cases hrest
                    | _ => rw [htk0] at hcap0Ok; cases hcap0Ok
  · -- Case 2: 2-arg `decode_from`
    rename_i fid'
    have hfidEq : fid = fid' := by simp [FnRec.func?, horig] at hfid; exact hfid.symm
    subst hfidEq
    obtain ⟨hszA, hszV, hinRel, _⟩ := ha
    have harity : r.arity = 2 := by simp [FnRec.arity, horig]
    rw [harity] at hszA; rw [hparams] at hszV
    cases vs with
    | nil => simp at hszV
    | cons hv0 vr1 => cases vr1 with
      | nil => simp at hszV
      | cons hv1 vr2 => cases vr2 with
        | cons _ _ => simp at hszV
        | nil =>
          have hin0 := hinRel 0 _ hv0 (by rw [hparams]; rfl) rfl
          have hin1 := hinRel 1 _ hv1 (by rw [hparams]; rfl) rfl
          simp only [InputRelB] at hin0 hin1
          obtain ⟨a0, ha0, hvr0⟩ := hin0
          obtain ⟨a1, ha1, hvr1⟩ := hin1
          have hargsEq : args = #[a0, a1] := by
            cases hL : args.toList with
            | nil =>
              have : args.size = 0 := by rw [← Array.length_toList, hL]; rfl
              omega
            | cons x0 r1 => cases r1 with
              | nil =>
                have : args.size = 1 := by rw [← Array.length_toList, hL]; rfl
                omega
              | cons x1 r2 => cases r2 with
                | cons _ _ =>
                  have : args.size ≥ 3 := by rw [← Array.length_toList, hL]; simp
                  omega
                | nil =>
                  have ha' : args = #[x0, x1] := Array.toList_inj.mp (by simpa using hL)
                  subst ha'; simp at ha0 ha1; subst ha0; subst ha1; rfl
          subst hargsEq
          obtain ⟨pos, hposLt, rfl, rfl⟩ := unpackU256 a1 hv1 hvr1
          unfold decodeFromOk at hmatch
          cases hf : S.module.func? r.symbol with
          | none => rw [hf] at hmatch; cases hmatch
          | some f =>
            cases hb : bodyOf P fid with
            | none => rw [hf, hb] at hmatch; cases hmatch
            | some b =>
              rw [hf, hb] at hmatch; simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hmatch
              obtain ⟨hsb, _, hcap0Ok, hrest⟩ := hmatch
              cases hvi0 : b.values[0]? with
              | none => rw [hvi0] at hcap0Ok; cases hcap0Ok
              | some vi0 =>
                rw [hvi0] at hcap0Ok; dsimp only at hcap0Ok
                cases hti0 : P.types[vi0.ty]? with
                | none => rw [hti0] at hcap0Ok; cases hcap0Ok
                | some ti0 =>
                  rw [hti0] at hcap0Ok; dsimp only at hcap0Ok
                  cases htk0 : ti0.kind with
                  | capability ck0 tgt0 =>
                    generalize hp : f.params = ps at hrest; generalize hb0 : f.blocks.head? = mh at hrest; generalize hn0 : b.blocks[0]? = mnb0 at hrest
                    split at hrest; swap; · cases hrest
                    rename_i p0 t0 p1 b0 nb0
                    simp only [Bool.and_eq_true, bne_iff_ne, List.isEmpty_iff, Array.isEmpty_iff, and_assoc] at hrest
                    obtain ⟨_, hne, hb0p, hb0b, _, hrest⟩ := hrest
                    cases ht0 : b0.term with
                    | base bt0 =>
                      cases bt0 with
                      | jump bid1 =>
                        rw [ht0] at hrest; dsimp only at hrest
                        cases hb1 : f.block? bid1 with
                        | none => rw [hb1] at hrest; cases hrest
                        | some b1 =>
                          rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
                          obtain ⟨hb1p, hb1s⟩ := hrest
                          split at hb1s; swap; · cases hb1s
                          rename_i vCop _ gCopU p0a p1a vPtr vCop1 vLen vCop2 vUsize gW2UU vLen1
                              vEnc vCop3 vOut _ gFvU vPtr1 vUsize1 vEnc1 vOut'
                              st0 nCop0 sp0 gCopN aCop eCop s1 nCop fCop s2 nPtr pPtr pthPtr
                              s3 nLen pLen pthLen s4 nUsize sp4 gW2UN aW2U eW2U
                              s5 nEnc pEnc pthEnc s6 nOut sp6 gFvN aFv eFv ro h1b h1t hns0 hnt0
                          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hb1s
                          obtain ⟨rfl, rfl, hndU, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                              hnCop0Lt, hnCopLt, hnPtrLt, hnLenLt, hnUsizeLt, hnEncLt, hnOutLt, hndN,
                              hcopOk, haCop, hfCop, hpPtr, hpthPtr, hpLen, hpthLen, hw2uOk, haW2U,
                              hpEnc, hpthEnc, hfvOk, haFv, hro⟩ := hb1s
                          simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hndU hndN
                          obtain ⟨base, s0, c0, path0, x0, hbaseLt, rfl, hc0, hget0, hck0, hrel0, ha0Case⟩ :=
                            unpackCallData a0 hv0 b vi0 ti0 ck0 tgt0 hvr0
                          have hent : EnterOk P (specHost regionLen creations) I fid #[a0, .int pos] effects s w
                              (((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell c0 path0))).setVal 1 (.int pos)) s0 w := by
                            have he := enterSimpleBody2_eff_cap0 (host := specHost regionLen creations) (I := I)
                              (v0 := a0) (n1 := pos) (effects := effects) (s := s) (w := w)
                              hb hsb hvi0 hti0 htk0
                            cases a0 with
                            | ref r0 =>
                              obtain ⟨rfl, rfl⟩ := ha0Case
                              exact he
                            | word _ | item | bool _ | int _ | ptr _ | agg _ | variant _ _ =>
                              obtain ⟨rfl, rfl, rfl⟩ := ha0Case
                              exact he
                          obtain ⟨env0, hp0, hp1U, hblks0⟩ := execFunc_enter_2 hf hp hne hb0 hrun
                          obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
                          rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
                          have hblks1 := hblocks_jump_next_ds ht0 hres0
                          obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                          rw [h1b] at hbm1
                          obtain ⟨oCop, hccop, hcontCop⟩ := hbody_call_out_ds (vs := [.agg [.int 256 base], .int 256 pos]) hbm1 (by simp [evalOp, hp0, hp1U])
                          have hnf := simpleBody_noFlags hsb
                          have hent0 := simpleBody_entry hsb
                          have hvalLe := simpleBody_valLe hsb
                          let fr0 := ((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell c0 path0))).setVal 1 (.int pos)
                          have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
                          have hSt0 : ∀ (k : Nat) st_k, (([⟨st0, .define nCop0 (.call sp0 gCopN aCop eCop)⟩,
                              ⟨s1, .define nCop (.forward fCop)⟩, ⟨s2, .define nPtr (.projectValue pPtr pthPtr)⟩,
                              ⟨s3, .define nLen (.projectValue pLen pthLen)⟩, ⟨s4, .define nUsize (.call sp4 gW2UN aW2U eW2U)⟩,
                              ⟨s5, .define nEnc (.projectValue pEnc pthEnc)⟩, ⟨s6, .define nOut (.call sp6 gFvN aFv eFv)⟩] : List Fe.IR.Statement)[k]? = some st_k) → nb0.statements[k]? = some st_k := by
                            intro k st_k hk; rw [← Array.getElem?_toList, hns0]; exact hk
                          obtain ⟨heCop, hmaCop⟩ := mapM_args_2_ds (fr := fr0) haCop
                            (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                            (by simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
                          subst heCop
                          have hcopBody : (nBodyOf P gCopN).isSome = true := by
                            unfold copyDynPayloadFromOk at hcopOk
                            cases hbc : bodyOf P gCopN with | none => cases hfu : S.module.func? gCopU <;> simp [hbc, hfu] at hcopOk | some _ => exact bodyOf_nBodyOf_isSome hbc
                          rcases copyDynPayloadFrom_sound (regionLen := regionLen) (creations := creations)
                              (rest := { fr0 with work := [], pending := some ⟨.define nCop0, #[]⟩ } :: rest)
                              hcopOk hrel0 hbudSt hc0 hget0 hbaseLt hposLt hccop with
                            ⟨G', w', st', e, len, hlenMax, henc64, heMem, heLen, hGle, hobjs, hsp, hrel', hwr', hccopU, hccopN⟩ | ⟨hccopU, hccopEx⟩
                          · subst hccopU
                            let enc := 32 + ((len + 31) / 32) * 32
                            have hlenLt : len < 2 ^ 256 := by unfold maxDynLen at hlenMax; omega
                            have hencLt : enc < 2 ^ 256 := by omega
                            obtain ⟨env1, hbv1, hbm1_1⟩ := hcontCop
                            have he1 := bindVals_one_eq hbv1; subst he1
                            obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1 (by simp [stepInst, evalOp]; exact ⟨rfl, rfl⟩)
                            have he2 := bindVals_one_eq hbv2; subst he2
                            obtain ⟨env3, hbv3, hbm1_3⟩ := hbody_step_ok_ds hbm1_2 (by
                              simp only [stepInst, evalOp]
                              rw [insert_ne (Ne.symm hndU.1.1), Std.TreeMap.getElem?_insert_self]
                              rfl)
                            have he3 := bindVals_one_eq hbv3; subst he3
                            obtain ⟨oW2U, hcw2u, hcontW2U⟩ := hbody_call_out_ds (vs := [.int 256 len]) hbm1_3 (by simp [evalOp])
                            have hnst0 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                              ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩
                              hmaCop hcopBody (by rw [h0sz]; exact hnCop0Lt) (by simp [fr0, frame0]) hccopN
                            let fr1 := (fr0.setVal nCop0 (.agg #[.ptr e.addr, .int len, .int enc])).succ
                            have hnst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                              (fr := fr1) (blk := nb0) (rest := rest) (s := s0) (w := w')
                              ⟨hnf, by simp [fr1, fr0, frame0, hent0, hn0], hSt0 1 _ rfl, rfl⟩
                              (by rw [hfCop]; exact succ_setVal_env_self (by rw [h0sz]; exact hnCop0Lt))
                              (by simp [fr1, h0sz, hnCopLt])
                            let fr2 := (fr1.setVal nCop (.agg #[.ptr e.addr, .int len, .int enc])).succ
                            have hpthPtr' := stepArr_field_eq hpthPtr; subst hpthPtr'
                            have hpthLen' := stepArr_field_eq hpthLen; subst hpthLen'
                            have hpthEnc' := stepArr_field_eq hpthEnc; subst hpthEnc'
                            have hnst2 := step_define_projectField (P := P) (host := specHost regionLen creations) (I := I)
                              (fr := fr2) (blk := nb0) (rest := rest) (s := s0) (w := w')
                              ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, hn0], hSt0 2 _ rfl, rfl⟩
                              (by rw [hpPtr]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnCopLt])) rfl
                              (by simp [fr2, fr1, h0sz, hnPtrLt])
                            let fr3 := (fr2.setVal nPtr (.ptr e.addr)).succ
                            have hnst3 := step_define_projectField (P := P) (host := specHost regionLen creations) (I := I)
                              (fr := fr3) (blk := nb0) (rest := rest) (s := s0) (w := w')
                              ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 3 _ rfl, rfl⟩
                              (by rw [hpLen]; simp only [fr3, succ_setVal_env_ne hndN.2.1.1]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnCopLt])) rfl
                              (by simp [fr3, fr2, fr1, h0sz, hnLenLt])
                            let fr4 := (fr3.setVal nLen (.int len)).succ
                            obtain ⟨heW2U, hmaW2U⟩ := mapM_args_1_ds (fr := fr4) haW2U
                              (by exact succ_setVal_env_self (by simp [fr3, fr2, fr1, h0sz, hnLenLt]))
                            subst heW2U
                            have hw2uBody : (nBodyOf P gW2UN).isSome = true := by
                              unfold wordToUsizeOk at hw2uOk; simp only [Bool.and_eq_true] at hw2uOk
                              cases hbw : bodyOf P gW2UN with | none => simp [hbw] at hw2uOk | some _ => exact bodyOf_nBodyOf_isSome hbw
                            obtain ⟨hcw2uU, hcw2uN⟩ := wordToUsize_sound (regionLen := regionLen) (creations := creations)
                              (rest := { fr4 with work := [], pending := some ⟨.define nUsize, #[]⟩ } :: rest)
                              (s := s0) (w := w') hw2uOk hlenLt hcw2u
                            subst hcw2uU
                            obtain ⟨env4, hbv4, hbm1_4⟩ := hcontW2U
                            have he4 := bindVals_one_eq hbv4; subst he4
                            obtain ⟨env5, hbv5, hbm1_5⟩ := hbody_step_ok_ds hbm1_4 (by
                              simp only [stepInst, evalOp]
                              rw [insert_ne (Ne.symm hndU.1.2.2.1), insert_ne (Ne.symm hndU.1.2.1),
                                insert_ne (Ne.symm hndU.1.1), Std.TreeMap.getElem?_insert_self]
                              rfl)
                            have he5 := bindVals_one_eq hbv5; subst he5
                            obtain ⟨oFv, hcfv, hcontFv⟩ := hbody_call_out_ds (vs := [.ptr e.block 0, .int 256 len, .int 256 enc]) hbm1_5 (by
                              simp only [List.mapM_cons, List.mapM_nil, evalOp, Option.pure_def]
                              rw [insert_ne (Ne.symm hndU.2.1.2.2.1), insert_ne (Ne.symm hndU.2.1.2.1),
                                insert_ne (Ne.symm hndU.2.1.1), Std.TreeMap.getElem?_insert_self,
                                insert_ne (Ne.symm hndU.2.2.2.1.1), Std.TreeMap.getElem?_insert_self,
                                Std.TreeMap.getElem?_insert_self]
                              rfl)
                            have hnst4 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                              ⟨hnf, by simp [fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 4 _ rfl, rfl⟩
                              hmaW2U hw2uBody (by simp [fr4, fr3, fr2, fr1, h0sz, hnUsizeLt])
                              (by simp [fr4, fr3, fr2, fr1, fr0, frame0]) hcw2uN
                            let fr5 := (fr4.setVal nUsize (.int len)).succ
                            have hnst5 := step_define_projectField (P := P) (host := specHost regionLen creations) (I := I)
                              (fr := fr5) (blk := nb0) (rest := rest) (s := s0) (w := w')
                              ⟨hnf, by simp [fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 5 _ rfl, rfl⟩
                              (by rw [hpEnc]; simp only [fr5, succ_setVal_env_ne hndN.2.1.2.2.1,
                                  fr4, succ_setVal_env_ne hndN.2.1.2.1,
                                  fr3, succ_setVal_env_ne hndN.2.1.1]; exact succ_setVal_env_self (by simp [fr1, h0sz, hnCopLt])) rfl
                              (by simp [fr5, fr4, fr3, fr2, fr1, h0sz, hnEncLt])
                            let fr6 := (fr5.setVal nEnc (.int enc)).succ
                            obtain ⟨heFv, hmaFv⟩ := mapM_args_3_ds (fr := fr6) haFv
                              (by simp only [fr6, succ_setVal_env_ne hndN.2.2.1.2.2.1,
                                  fr5, succ_setVal_env_ne hndN.2.2.1.2.1,
                                  fr4, succ_setVal_env_ne hndN.2.2.1.1]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hnPtrLt]))
                              (by simp only [fr6, succ_setVal_env_ne hndN.2.2.2.2.1.1]; exact succ_setVal_env_self (by simp [fr4, fr3, fr2, fr1, h0sz, hnUsizeLt]))
                              (by exact succ_setVal_env_self (by simp [fr5, fr4, fr3, fr2, fr1, h0sz, hnEncLt]))
                            subst heFv
                            have hfvBody : (nBodyOf P gFvN).isSome = true := by
                              unfold fromValidatedAbiTailOk at hfvOk
                              split at hfvOk
                              · rename_i _ _ _ _ _ _ _ hbn; exact bodyOf_nBodyOf_isSome hbn
                              · cases hfvOk
                            obtain ⟨hcfvU, hcfvN⟩ := fromValidatedAbiTail_sound (regionLen := regionLen) (creations := creations)
                              (rest := { fr6 with work := [], pending := some ⟨.define nOut, #[]⟩ } :: rest)
                              (s := s0) (w := w') (addr := e.addr) hfvOk (by decide) hlenLt hencLt hcfv
                            subst hcfvU
                            obtain ⟨env6, hbv6, hbm1_6⟩ := hcontFv
                            have he6 := bindVals_one_eq hbv6; subst he6
                            have h1eq := hbody_nil_eq hbm1_6; subst h1eq
                            have hoU := hblocks_ret_vals_ds h1t (by simp [evalOp]; rfl) hres1
                            have hnst6 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                              ⟨hnf, by simp [fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0], hSt0 6 _ rfl, rfl⟩
                              hmaFv hfvBody (by simp [fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnOutLt])
                              (by simp [fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0]) hcfvN
                            let fr7 := (fr6.setVal nOut (.agg #[.ptr e.addr, .int len, .int enc])).succ
                            have hretAt : AtReturn fr7 (.agg #[.ptr e.addr, .int len, .int enc]) :=
                              atReturn_some_ds hnf (by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0, hent0, hn0])
                                (by rw [← Array.getElem?_toList, hns0]; rfl) hnt0 rfl
                                (by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0])
                                (by simp [fr7, fr6, fr5, fr4, fr3, fr2, fr1, fr0, frame0])
                                (by rw [hro]; exact succ_setVal_env_self (by simp [fr6, fr5, fr4, fr3, fr2, fr1, h0sz, hnOutLt]))
                            constructor
                            · intro vals hs' ho
                              rw [hoU] at ho; cases ho
                              have hvalRel : ValRel G' s0 .dynString (.agg #[.ptr e.addr, .int len, .int enc])
                                  (some (.agg [.ptr e.block 0, .int 256 len, .int 256 enc])) := by
                                unfold ValRel
                                exact ⟨e.addr, len, enc, e.block, 0, len, enc, e, rfl, rfl, heMem, rfl,
                                  by omega, rfl, rfl, rfl, by omega, hencLt, fun j hj => by simpa using hwr' j hj⟩
                              exact ⟨G', .agg #[.ptr e.addr, .int len, .int enc], s0, w', hGle, by omega,
                                cellsKeep_trans_objs hck0 hobjs,
                                ⟨fr0, s0, w, fr7, hent,
                                  hnst0.trans ((Steps.single hnst1).trans ((Steps.single hnst2).trans
                                    ((Steps.single hnst3).trans (hnst4.trans ((Steps.single hnst5).trans hnst6))))), hretAt⟩,
                                hvalRel, hrel'⟩
                            · intro out ho _; rw [hoU] at ho; cases ho
                          · subst hccopU; subst hcontCop
                            have hoU := hres1
                            constructor
                            · intro vals hs' ho; rw [hoU] at ho; cases ho
                            · intro out ho _
                              rw [hoU] at ho; cases ho
                              obtain ⟨mE, sE, wE, hstE, hexitE⟩ := steps_call_body_exit (host := specHost regionLen creations) (I := I)
                                ⟨hnf, by simp [fr0, frame0, hent0, hn0], hSt0 0 _ rfl, rfl⟩ hmaCop hcopBody hccopEx
                              exact ⟨.revert .empty, .inr ⟨fr0, s0, w, mE, sE, wE, hent, hstE, hexitE⟩, ⟨.revert .empty, rfl, .revert .empty⟩⟩
                      | _ => rw [ht0] at hrest; cases hrest
                    | _ => rw [ht0] at hrest; cases hrest
                  | _ => rw [htk0] at hcap0Ok; cases hcap0Ok
  · cases hmatch

end Fe.Link2.BytesDecode
