import Fe.Sonatina.Link2.DynStringCheck
import Fe.Sonatina.Link2.DynStringMem
import Fe.Sonatina.Link2.DynStringStoreHelpers
import Fe.Sonatina.Link2.DynStringStoreHelpers2
import Fe.Sonatina.Link2.EventsBodyHelpers
import Fe.Sonatina.Link2.EventsEncode
import Fe.Sonatina.Link2.Blocks

/-!
# Soundness for `core::abi::Bytes::byte_at` (`impl_Bytes__byte_at`)

Whole-function recognizer (`bytesByteAtRecOk`) and soundness proof (`bytesByteAtRec_sound`) for
`core::abi::Bytes::byte_at(self : view Bytes, index : usize) -> u8`:
- Zero heap allocations (`budget = 0`).
- If `index < len`: reads the byte at `ptr + 32 + index` from EVM memory (guaranteed written by
  `ValRel G s (.snap .dynString)`) and returns it as `u8`.
- If `index ≥ len`: panics with `Panic(0x32)` (index out of bounds).
-/

namespace Fe.Link2.BytesByteAt

open Ethereum Ethereum.EVM Fe Fe.IR Fe.Sem Fe.EVM Fe.Link2 Fe.Link2.Events Fe.Link2.DynString
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HSection HModule HFunc HBlock BOut FOut MByte
  ExecBody ExecBlocks ExecFunc stepInst stepTerm evalOp bindVals)

/-! ## Section 1: Small Helpers -/

private theorem ba_get!_eq (a : ByteArray) {i : Nat} (_hi : i < a.size) :
    a.get! i = a.data[i]! := rfl

private theorem bytesNat_read1 (m : ByteArray) (addr : Nat) (hfit : addr + 1 ≤ m.size) :
    Fe.Sem.bytesNat (m.readWithPadding addr 1) = (m.get! addr).toNat := by
  have hsz : (m.readWithPadding addr 1).size = 1 := readWithPadding_size_of_le m addr 1 hfit
  have hg0 := readWithPadding_get!_of_le m addr 1 0 hfit (by omega)
  simp only [Nat.add_zero] at hg0
  have hdata : (m.readWithPadding addr 1).data.toList = [m.get! addr] := by
    apply List.ext_getElem
    · rw [Array.length_toList]; exact hsz
    · intro i hi1 hi2
      have hi0 : i = 0 := by simp at hi2; exact hi2
      subst hi0
      have h0lt : 0 < (m.readWithPadding addr 1).data.size := by change 0 < (m.readWithPadding addr 1).size; omega
      have hget : (m.readWithPadding addr 1).data.toList[0] = (m.readWithPadding addr 1).get! 0 := by
        rw [ba_get!_eq _ h0lt, getElem!_pos _ 0 h0lt]; rfl
      rw [hget, hg0]; rfl
  unfold Fe.Sem.bytesNat
  rw [← Array.foldl_toList, hdata]
  simp

private theorem hbody_nil_eq {S : HSection} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State} {bo : BOut}
    (h : ExecBody S I env [] st bo) : bo = .cont env st := by
  cases h; rfl

private theorem bindVals_one_eq {structs : List (String × List Fe.Sonatina.Ty)} {env env1 : HEnv}
    {z : Nat} {ty : Fe.Sonatina.Ty} {v : Fe.Sonatina.H.Val}
    (h : bindVals structs env [(z, ty)] [v] = some env1) : env1 = env.insert z v := by
  simp only [bindVals, List.length_singleton, beq_self_eq_true, List.zip_cons_cons, List.zip_nil_left,
    List.all_cons, List.all_nil, Bool.and_true, Bool.true_and] at h
  split at h
  · simp only [List.foldl_cons, List.foldl_nil, Option.some.injEq] at h; exact h.symm
  · cases h

private theorem bindVals_nil_eq {structs : List (String × List Fe.Sonatina.Ty)} {env env1 : HEnv}
    (h : bindVals structs env [] [] = some env1) : env1 = env := by
  simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil,
    Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at h
  exact h.symm

private theorem execFunc_enter_2 {S : HSection} {I : ExecutionEnv} {g : String} {v0 v1 : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut} {f : HFunc} {p0 p1 : Nat} {t0 t1 : Fe.Sonatina.Ty} {b0 : HBlock}
    (hf : S.module.func? g = some f) (hp : f.params = [(p0, t0), (p1, t1)]) (hne : p0 ≠ p1)
    (hb0 : f.blocks.head? = some b0)
    (hrun : ExecFunc S I g [v0, v1] st o) :
    ∃ env0, env0[p0]? = some v0 ∧ env0[p1]? = some v1 ∧ ExecBlocks S I f env0 none b0.id st o := by
  cases hrun with
  | mk hf' hb0' hbv hblks =>
    rw [hf] at hf'; cases hf'
    rw [hb0] at hb0'; cases hb0'
    rw [hp] at hbv
    simp only [bindVals, List.length_cons, List.length_nil, beq_self_eq_true, List.zip_cons_cons,
      List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true, Bool.true_and] at hbv
    split at hbv
    · simp only [List.foldl_cons, List.foldl_nil, Option.some.injEq] at hbv
      subst hbv
      refine ⟨_, ?_, Std.TreeMap.getElem?_insert_self, hblks⟩
      rw [insert_ne (Ne.symm hne), Std.TreeMap.getElem?_insert_self]
    · cases hbv

private theorem execFunc_enter_1 {S : HSection} {I : ExecutionEnv} {g : String} {v0 : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut} {f : HFunc} {p0 : Nat} {t0 : Fe.Sonatina.Ty} {b0 : HBlock}
    (hf : S.module.func? g = some f) (hp : f.params = [(p0, t0)]) (hb0 : f.blocks.head? = some b0)
    (hrun : ExecFunc S I g [v0] st o) :
    ∃ env0, env0[p0]? = some v0 ∧ ExecBlocks S I f env0 none b0.id st o := by
  cases hrun with
  | mk hf' hb0' hbv hblks =>
    rw [hf] at hf'; cases hf'
    rw [hb0] at hb0'; cases hb0'
    rw [hp] at hbv
    have he := bindVals_one_eq hbv
    subst he
    exact ⟨_, Std.TreeMap.getElem?_insert_self, hblks⟩

private theorem execFunc_enter_0 {S : HSection} {I : ExecutionEnv} {g : String}
    {st : Fe.Sonatina.H.State} {o : FOut} {f : HFunc} {b0 : HBlock}
    (hf : S.module.func? g = some f) (hp : f.params = []) (hb0 : f.blocks.head? = some b0)
    (hrun : ExecFunc S I g [] st o) :
    ExecBlocks S I f ({} : HEnv) none b0.id st o := by
  cases hrun with
  | mk hf' hb0' hbv hblks =>
    rw [hf] at hf'; cases hf'
    rw [hb0] at hb0'; cases hb0'
    rw [hp] at hbv
    have he := bindVals_nil_eq hbv
    subst he
    exact hblks

private theorem block?_of_head? {f : HFunc} {b0 : HBlock} (h : f.blocks.head? = some b0) :
    f.block? b0.id = some b0 := by
  cases hbs : f.blocks with
  | nil => rw [hbs] at h; cases h
  | cons hd tl =>
    rw [hbs] at h; cases h
    simp [Fe.Sonatina.H.HFunc.block?, hbs]

private theorem setVal_env_self {fr : Frame} {v : ValueId} {x : Value} (h : v < fr.env.size) :
    (fr.setVal v x).env[v]? = some (some x) := by
  simp [Frame.setVal, h]

private theorem setVal_env_ne {fr : Frame} {v w : ValueId} {x : Value} (h : v ≠ w) :
    (fr.setVal v x).env[w]? = fr.env[w]? := by
  simp [Frame.setVal, h]

@[simp] private theorem jumpArgs_nil_env (fr : Frame) (b : BlockId) :
    (fr.jumpArgs b [] []).env = fr.env := rfl
@[simp] private theorem jumpArgs_nil_body (fr : Frame) (b : BlockId) :
    (fr.jumpArgs b [] []).body = fr.body := rfl
@[simp] private theorem jumpArgs_nil_block (fr : Frame) (b : BlockId) :
    (fr.jumpArgs b [] []).block = b := rfl
@[simp] private theorem jumpArgs_nil_stmt (fr : Frame) (b : BlockId) :
    (fr.jumpArgs b [] []).stmt = 0 := rfl
@[simp] private theorem jumpArgs_nil_work (fr : Frame) (b : BlockId) :
    (fr.jumpArgs b [] []).work = [] := rfl
@[simp] private theorem jumpArgs_nil_sessions (fr : Frame) (b : BlockId) :
    (fr.jumpArgs b [] []).sessions = fr.sessions := rfl
@[simp] private theorem jumpArgs_nil_borrows (fr : Frame) (b : BlockId) :
    (fr.jumpArgs b [] []).borrows = fr.borrows := rfl
@[simp] private theorem jumpArgs_nil_pending (fr : Frame) (b : BlockId) :
    (fr.jumpArgs b [] []).pending = fr.pending := rfl

private theorem frame_slide_eq (fr : Frame) :
    { { fr with sessions := #[], pending := some ⟨.slide, #[]⟩ } with pending := none, work := [] } =
      { fr with sessions := #[], pending := none, work := [] } := rfl

private theorem succ_clear_env (fr : Frame) :
    ({ fr with sessions := #[], pending := none, work := [] }.succ).env = fr.env := rfl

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

private theorem cellsKeep_trans_sameG {base : Nat} {s0 s1 s2 : InterpState} {G : W}
    (h1 : CellsKeep base s0 s1 G G) (h2 : CellsKeep base s1 s2 G G) :
    CellsKeep base s0 s2 G G :=
  ⟨Nat.le_trans h1.1 h2.1,
   fun i hi hfr => by rw [h2.2.1 i hi hfr, h1.2.1 i hi hfr],
   fun e he hi => ⟨e, he, rfl⟩,
   fun i hi x hx => let ⟨x1, hx1⟩ := h1.2.2.2 i hi x hx; h2.2.2.2 i hi x1 hx1⟩

private theorem simpleBody_noFlags {P : Program} {b : Body} {n : Nat} {caps : List Nat}
    (h : simpleBody P b n caps = true) : NoFlags b := by
  unfold simpleBody at h
  simp only [Bool.and_eq_true] at h
  exact simpleNoFlags_noFlags h.1.1.2

private theorem simpleBody_entry {P : Program} {b : Body} {n : Nat} {caps : List Nat}
    (h : simpleBody P b n caps = true) : b.entry = 0 := by
  unfold simpleBody at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1

private theorem simpleBody_valLe {P : Program} {b : Body} {n : Nat} {caps : List Nat}
    (h : simpleBody P b n caps = true) : n ≤ b.values.size := by
  unfold simpleBody at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

private theorem bodyOf_nBodyOf_isSome {P : Program} {g : FuncId} {b : Body}
    (h : bodyOf P g = some b) : (nBodyOf P g).isSome = true := by
  obtain ⟨fn, o, p, d, r, hfn, hfk⟩ := bodyOf_func_kind h
  simp [nBodyOf, hfn, hfk]

private theorem yield_step_local {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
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
    hflB, htm, execTerminator, Frame.value, hyv, hjump, hpend, hnoSess, Bool.false_eq_true, ↓reduceIte,
    c1, hdef, hnxt]
  rfl

private theorem stepTo_projectVariant_local {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {id v k idx : Nat} {op : Operand} {xs : Array Value} {xk : Value}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨id, .define v (.projectValue op #[.variantField k idx])⟩)
    (hx : fr.env[op.value]? = some (some (.variant k xs))) (hxk : xs[idx]? = some xk) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v xk).succ :: rest⟩ s w := by
  unfold StepTo
  rw [step_atStmt P host hat]
  have hfold : ((#[Step.variantField k idx].foldlM (projectValue fr) (.variant k xs) : InterpM Env World Value)) = pure xk := by
    rw [← Array.foldlM_toList]
    simp only [List.foldlM_cons, List.foldlM_nil, projectValue, beq_self_eq_true, ↓reduceIte, hxk,
      expectSome_some, pure_bind]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hx, pure_bind, hfold, define_eq hv,
    next_eq (fr := fr.setVal v xk) hat.flags hat.block hat.stmt]
  rfl

/-- Enter a 2-arg `simpleBody P b 2 [0]` with arbitrary `effects` (unused since all inputs are params),
    when arg 0 is either a `.ref` (no cell allocated) or an owned value (materialized into fresh cell `s.cells.size`). -/
private theorem enterSimpleBody2_eff {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {v0 v1 : Value} {effects : Array (Nat × Ref)}
    {vi0 : ValueInfo} {ti0 : TypeInfo} {ck0 : CapabilityKind} {tgt0 : TypeId}
    {s : InterpState} {w : World}
    (hfn : bodyOf P fid = some b) (hsb : simpleBody P b 2 [0] = true)
    (hvi0 : b.values[0]? = some vi0) (hti0 : P.types[vi0.ty]? = some ti0)
    (htk0 : ti0.kind = .capability ck0 tgt0) :
    match v0 with
    | .ref r =>
      EnterOk P host I fid #[.ref r, v1] effects s w
        (((frame0 fid b #[] s.cells.size).setVal 0 (.ref r)).setVal 1 v1) s w
    | _ =>
      let s0 : InterpState := { s with cells := s.cells.push (some v0), tys := s.tys.push tgt0 }
      EnterOk P host I fid #[v0, v1] effects s w
        (((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell s.cells.size []))).setVal 1 v1) s0 w := by
  obtain ⟨fn, o, p, d, r, hf, hk⟩ := bodyOf_func_kind hfn
  unfold simpleBody at hsb
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hsb
  obtain ⟨⟨⟨⟨⟨⟨hent, hpc⟩, hroots⟩, hisz⟩, hnf⟩, hvsz⟩, hinps⟩ := hsb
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
  | cons in0 rest0 =>
    cases rest0 with
    | nil =>
      have : b.inputs.size = 1 := by rw [← Array.length_toList, hinL]; rfl
      omega
    | cons in1 rest1 =>
      cases rest1 with
      | cons _ _ =>
        have : b.inputs.size ≥ 3 := by rw [← Array.length_toList, hinL]; simp
        omega
      | nil =>
        have hget0 : b.inputs[0]? = some in0 := by rw [← Array.getElem?_toList, hinL]; rfl
        have hget1 : b.inputs[1]? = some in1 := by rw [← Array.getElem?_toList, hinL]; rfl
        have h0 := hinps 0 (by decide)
        have h1 := hinps 1 (by decide)
        rw [hget0, hvi0] at h0
        rw [hget1] at h1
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
        subst idx0
        have hiv0' : iv0 = 0 := by
          cases iv0 with
          | zero => rfl
          | succ _ => cases hiv0
        subst hiv0'
        cases hvi1 : b.values[1]? with
        | none => rw [hvi1] at h1; simp at h1
        | some vi1 =>
          rw [hvi1] at h1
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
          subst idx1
          have hiv1' : iv1 = 1 := by
            cases iv1 with
            | zero => cases hiv1
            | succ n =>
              cases n with
              | zero => rfl
              | succ _ => cases hiv1
          subst hiv1'
          have hncap1' : capTy P vi1.ty = false := by
            simpa [List.contains, List.elem, show (1 == 0) = false from rfl] using hncap1
          have hmat1 : (materialize P vi1.ty v1 : InterpM Fe.EVM.Env World Value) = pure v1 :=
            materialize_nonCap hty1Some hncap1'
          have hfrSz : frInit.env.size = b.values.size := by simp [frInit, frame0]
          have hvt0 : (frInit.valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
            simp [Frame.valueTy, frInit, frame0, hvi0, expectSome_some]
          have hdef0 : ∀ w0, (frInit.define 0 w0 : InterpM Fe.EVM.Env World Frame) = pure (frInit.setVal 0 w0) :=
            fun _ => define_eq (by rw [hfrSz]; exact Nat.lt_of_lt_of_le (by decide) hvsz)
          have hvt1 : ∀ w0, ((frInit.setVal 0 w0).valueTy 1 : InterpM Fe.EVM.Env World TypeId) = pure vi1.ty :=
            fun _ => by simp [Frame.valueTy, Frame.setVal, frInit, frame0, hvi1, expectSome_some]
          have hdef1 : ∀ w0, ((frInit.setVal 0 w0).define 1 v1 : InterpM Fe.EVM.Env World Frame) =
              pure ((frInit.setVal 0 w0).setVal 1 v1) :=
            fun _ => define_eq (by simp [Frame.setVal, hfrSz]; exact Nat.lt_of_lt_of_le (by decide) hvsz)
          have hszA : ∀ (a : Value), (#[a, v1] : Array Value).size = 2 := fun _ => rfl
          have ha0 : ∀ (a : Value), (#[a, v1] : Array Value)[0]? = some a := fun _ => rfl
          have ha1 : ∀ (a : Value), (#[a, v1] : Array Value)[1]? = some v1 := fun _ => rfl
          cases v0 with
          | ref r0 =>
            have hmat0 : (materialize P vi0.ty (.ref r0) : InterpM Fe.EVM.Env World Value) = pure (.ref r0) := by
              unfold materialize; simp [typeInfo, hti0, htk0]
            unfold EnterOk
            simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, hszA, bne_self_eq_false,
              Bool.false_eq_true, ↓reduceIte, hroots, Array.mapM_empty, hfrInit, hfl,
              ← Array.foldlM_toList, hinL, List.foldlM_cons, List.foldlM_nil, ha0, hvt0]
            cases r0 with
            | host sp _ _ =>
              cases sp <;> (
                simp only [hmat0, pure_bind, hdef0, ha1, expectSome_some, hvt1]
                cases v1 with
                | ref r1 =>
                  cases r1 with
                  | host sp1 _ _ => cases sp1 <;> (simp only [hmat1, pure_bind, hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl)
                  | _ => simp only [hmat1, pure_bind, hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl
                | _ => simp only [hmat1, pure_bind, hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl)
            | _ =>
              simp only [hmat0, pure_bind, hdef0, ha1, expectSome_some, hvt1]
              cases v1 with
              | ref r1 =>
                cases r1 with
                | host sp1 _ _ => cases sp1 <;> (simp only [hmat1, pure_bind, hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl)
                | _ => simp only [hmat1, pure_bind, hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl
              | _ => simp only [hmat1, pure_bind, hdef1, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl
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
            cases v1 with
            | ref r1 =>
              cases r1 with
              | host sp1 _ _ =>
                cases sp1 <;> (simp only [hmat1, pure_bind, hdef1,
                  StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hnc,
                  StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl)
              | _ =>
                simp only [hmat1, pure_bind, hdef1,
                  StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hnc,
                  StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl
            | _ =>
              simp only [hmat1, pure_bind, hdef1,
                StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind, hnc,
                StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]; rfl

/-! ## Section 2: U-side Structural Checkers -/

/-- Check U function `payload_ptr(v0 : @Bytes) -> i256`: `v3 = extract_value v0 0; v5 = add v3 32; return v5`. -/
def uPayloadPtrOk (U : HModule) (g : String) : Bool :=
  match U.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [(p0, t0)], some b0 =>
      isTripleI256Struct U t0 && b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(vPtr, .int 256)], .extractConst (.var p0') 0⟩,
             ⟨[(vOut, .int 256)], .base (.bin .add (.var vPtr') (.imm 256 32))⟩],
            .base (.ret [.var vOut']) =>
            p0' == p0 && vPtr' == vPtr && vOut' == vOut
          | _, _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

/-- Check U function `wrapping_mul(v0 : i256, v1 : i256) -> i256`: `v4 = mul v0 v1; return v4`. -/
def uWrappingMulOk (U : HModule) (g : String) : Bool :=
  match U.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [(p0, .int 256), (p1, .int 256)], some b0 =>
      p0 != p1 && b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(vOut, .int 256)], .base (.bin .mul (.var p0') (.var p1'))⟩],
            .base (.ret [.var vOut']) =>
            p0' == p0 && p1' == p1 && vOut' == vOut
          | _, _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

/-- Check U function `elem(v0 : i256, v1 : i256) -> i256`: `v4 = call wrapping_mul v1 1; v6 = add v0 v4; return v6`. -/
def uElemOk (U : HModule) (g : String) : Bool :=
  match U.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [(p0, .int 256), (p1, .int 256)], some b0 =>
      p0 != p1 && b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(vOff, .int 256)], .base (.call gMul [.var p1', .imm 256 1])⟩,
             ⟨[(vOut, .int 256)], .base (.bin .add (.var p0') (.var vOff'))⟩],
            .base (.ret [.var vOut']) =>
            p0' == p0 && p1' == p1 && vOff != p0 && vOff' == vOff && vOut' == vOut && uWrappingMulOk U gMul
          | _, _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

/-- Check U function `index_out_of_bounds()`: `evm_revert_word 0x4e487b71 50`. -/
def uIndexOobOk (U : HModule) (g : String) : Bool :=
  match U.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [], some b0 =>
      b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty && b1.body.isEmpty &&
          match b1.term with
          | .revertWord (.imm _ sel) (.imm _ 50) => sel == panicSel
          | _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

/-- Check U function `ptr_at(v0 : objref<@MemSlice>, v1 : i256) -> i256`. -/
def uPtrAtOk (U : HModule) (g : String) (slName : String) : Bool :=
  match U.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [(p0, .objRef (.struct s0)), (p1, .int 256)], some b0 =>
      s0 == slName && p0 != p1 && b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(vLenRef, _)], .objProj (.struct s1) (.var p0a) [.imm 256 1]⟩,
             ⟨[(vLen, .int 256)], .objLoad (.int 256) (.var vLenRef')⟩,
             ⟨[(vLt, .int 1)], .base (.cmp .lt (.var p1a) (.var vLen'))⟩,
             ⟨[(vNz, .int 1)], .base (.isZero (.var vLt'))⟩],
            .base (.br (.var vNz') _ bid3) =>
            s1 == slName && p0a == p0 && p1a == p1 &&
            vLenRef != p0 && vLenRef != p1 && vLenRef' == vLenRef &&
            vLen != p0 && vLen != p1 && vLen' == vLen &&
            vLt != p0 && vLt != p1 && vLt' == vLt &&
            vNz != p0 && vNz != p1 && vNz' == vNz &&
            match f.block? bid3 with
            | some b3 =>
              b3.phis.isEmpty && b3.body.isEmpty &&
              match b3.term with
              | .base (.jump bid4) =>
                match f.block? bid4 with
                | some b4 =>
                  b4.phis.isEmpty &&
                  match b4.body, b4.term with
                  | [⟨[(vPtrRef, _)], .objProj (.struct s4) (.var p0b) [.imm 256 0]⟩,
                     ⟨[(vPtr, .int 256)], .objLoad (.int 256) (.var vPtrRef')⟩,
                     ⟨[(vOut, .int 256)], .base (.call gElem [.var vPtr', .var p1b])⟩],
                    .base (.ret [.var vOut']) =>
                    s4 == slName && p0b == p0 && p1b == p1 &&
                    vPtrRef != p1 && vPtrRef' == vPtrRef &&
                    vPtr != p1 && vPtr' == vPtr && vOut' == vOut && uElemOk U gElem
                  | _, _ => false
                | none => false
              | _ => false
            | none => false
          | _, _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

/-- Check U function `get(v0 : objref<@MemSlice>, v1 : i256) -> @Option<u8>`. -/
def uMemSliceGetOk (U : HModule) (g : String) (slName : String) : Bool :=
  match U.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [(p0, .objRef (.struct s0)), (p1, .int 256)], some b0 =>
      s0 == slName && p0 != p1 && b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(vLenRef, _)], .objProj (.struct s1) (.var p0a) [.imm 256 1]⟩,
             ⟨[(vLen, .int 256)], .objLoad (.int 256) (.var vLenRef')⟩,
             ⟨[(vLt, .int 1)], .base (.cmp .lt (.var p1a) (.var vLen'))⟩,
             ⟨[(vNz, .int 1)], .base (.isZero (.var vLt'))⟩],
            .base (.br (.var vNz') bidNone bid3) =>
            s1 == slName && p0a == p0 && p1a == p1 &&
            vLenRef != p0 && vLenRef != p1 && vLenRef' == vLenRef &&
            vLen != p0 && vLen != p1 && vLen' == vLen &&
            vLt != p0 && vLt != p1 && vLt' == vLt &&
            vNz != p0 && vNz != p1 && vNz' == vNz &&
            match f.block? bidNone, f.block? bid3 with
            | some bNone, some b3 =>
              bNone.phis.isEmpty && b3.phis.isEmpty && b3.body.isEmpty &&
              (match bNone.body, bNone.term with
               | [⟨[(vNone, _)], .enumMake _ 0 []⟩], .base (.ret [.var vNone']) => vNone' == vNone
               | _, _ => false) &&
              match b3.term with
              | .base (.jump bid4) =>
                match f.block? bid4 with
                | some b4 =>
                  b4.phis.isEmpty &&
                  match b4.body, b4.term with
                  | [⟨[(vPtr, .int 256)], .base (.call gPtrAt [.var p0b, .var p1b])⟩,
                     ⟨[(vWord, .int 256)], .mloadBytes (.var vPtr') (.imm 256 1)⟩,
                     ⟨[(vByte, .int 8)], .base (.cast .trunc (.var vWord') (.int 8))⟩,
                     ⟨[(vSome, _)], .enumMake _ 1 [.op (.var vByte')]⟩],
                    .base (.ret [.var vSome']) =>
                    p0b == p0 && p1b == p1 &&
                    vPtr' == vPtr && vWord' == vWord && vByte' == vByte && vSome' == vSome &&
                    uPtrAtOk U gPtrAt slName
                  | _, _ => false
                | none => false
              | _ => false
            | _, _ => false
          | _, _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

/-- Check U function `impl_MemSlice__byte_at(v0 : objref<@MemSlice>, v1 : i256) -> i8`. -/
def uMemSliceByteAtOk (U : HModule) (g : String) (slName : String) : Bool :=
  match U.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [(p0, .objRef (.struct s0)), (p1, .int 256)], some b0 =>
      s0 == slName && p0 != p1 && b0.phis.isEmpty && b0.body.isEmpty &&
      match b0.term with
      | .base (.jump bid1) =>
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty &&
          match b1.body, b1.term with
          | [⟨[(vOpt, _)], .base (.call gGet [.var p0', .var p1'])⟩,
             ⟨[(vTag, _)], .enumTag (.var vOpt')⟩],
            .base (.brTable (.var vTag') none cases) =>
            p0' == p0 && p1' == p1 && vOpt' == vOpt && vTag != vOpt && vTag' == vTag &&
            uMemSliceGetOk U gGet slName &&
            match cases with
            | [(.imm _ 1, bidSome), (.imm _ 0, bidNone)] =>
              match f.block? bidSome, f.block? bidNone with
              | some bSome, some bNone =>
                bSome.phis.isEmpty && bNone.phis.isEmpty &&
                (match bSome.body, bSome.term with
                 | [⟨[], .enumAssertVariant (.var vOpt1) 1⟩,
                    ⟨[(vRes, .int 8)], .enumExtract (.var vOpt2) 1 0⟩],
                   .base (.jump bidRet) =>
                   vOpt1 == vOpt && vOpt2 == vOpt &&
                   match f.block? bidRet with
                   | some bRet =>
                     bRet.phis.isEmpty && bRet.body.isEmpty &&
                     bRet.term == .base (.ret [.var vRes])
                   | none => false
                 | _, _ => false) &&
                (match bNone.body, bNone.term with
                 | [⟨[], .base (.call gOob [])⟩], .base .unreachable => uIndexOobOk U gOob
                 | _, _ => false)
              | _, _ => false
            | _ => false
          | _, _ => false
        | none => false
      | _ => false
    | _, _ => false
  | none => false

/-- Check a chain of empty jump blocks from `bid` ending at `bRet` with `return vRes` (max fuel steps). -/
def reachesRetVar (f : HFunc) (vRes : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, bid =>
    match f.block? bid with
    | some blk =>
      blk.phis.isEmpty && blk.body.isEmpty &&
      match blk.term with
      | .base (.ret [.var v]) => v == vRes
      | .base (.jump nxt) => reachesRetVar f vRes fuel nxt
      | _ => false
    | none => false

/-- Check U function `impl_Bytes__byte_at(v0 : @Bytes, v1 : i256) -> i8`. -/
def uBytesByteAtOk (U : HModule) (g : String) : Bool :=
  match U.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [(p0, t0), (p1, .int 256)], some b0 =>
      isTripleI256Struct U t0 && p0 != p1 && b0.phis.isEmpty &&
      match b0.body, b0.term with
      | [⟨[(vObj, _)], .objAlloc (.struct slName)⟩], .base (.jump bid1) =>
        isPairI256Struct U (.struct slName) && vObj != p0 && vObj != p1 &&
        match f.block? bid1 with
        | some b1 =>
          b1.phis.isEmpty && b1.body.isEmpty &&
          match b1.term with
          | .base (.jump bid3) =>
            match f.block? bid3 with
            | some b3 =>
              b3.phis.isEmpty &&
              match b3.body, b3.term with
              | [⟨[(vPtr, .int 256)], .base (.call gPP [.var p0a])⟩,
                 ⟨[(vLen, .int 256)], .extractConst (.var p0b) 1⟩],
                .base (.jump bid5) =>
                p0a == p0 && p0b == p0 && uPayloadPtrOk U gPP &&
                vPtr != p0 && vPtr != p1 && vPtr != vObj &&
                vLen != p0 && vLen != p1 && vLen != vObj && vLen != vPtr &&
                match f.block? bid5 with
                | some b5 =>
                  b5.phis.isEmpty &&
                  match b5.body, b5.term with
                  | [⟨[(vAgg, _)], .aggMake (.struct slName1) [.op (.var vPtr'), .op (.var vLen')]⟩,
                     ⟨[], .objStore (.struct slName2) (.var vObj1) (.var vAgg')⟩],
                    .base (.jump bid4) =>
                    slName1 == slName && slName2 == slName &&
                    vPtr' == vPtr && vLen' == vLen &&
                    vAgg != p1 && vAgg != vObj && vAgg' == vAgg && vObj1 == vObj &&
                    match f.block? bid4 with
                    | some b4 =>
                      b4.phis.isEmpty && b4.body.isEmpty &&
                      match b4.term with
                      | .base (.jump bid2) =>
                        match f.block? bid2 with
                        | some b2 =>
                          b2.phis.isEmpty &&
                          match b2.body, b2.term with
                          | [⟨[(vRes, .int 8)], .base (.call gSliceByteAt [.var vObj2, .var p1b])⟩],
                            .base (.jump bidAfter) =>
                            vObj2 == vObj && p1b == p1 &&
                            uMemSliceByteAtOk U gSliceByteAt slName &&
                            reachesRetVar f vRes 6 bidAfter
                          | _, _ => false
                        | none => false
                      | _ => false
                    | none => false
                  | _, _ => false
                | none => false
              | _, _ => false
            | none => false
          | _ => false
        | none => false
      | _, _ => false
    | _, _ => false
  | none => false

/-! ## Section 3: N-side Structural Checkers -/

/-- Check N function `core::abi::Bytes::payload_ptr`: loads field 0 (`*u8`), calls `offset_bytes(ptr, 32)`. -/
def nPayloadPtrOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 1 [0] && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vPtr (.load pl0 _)⟩,
         ⟨_, .define v32 (.const c32)⟩,
         ⟨_, .define vOut (.call _ offN argsOff effsOff)⟩],
        .return (some ro) =>
        vPtr < b.values.size && v32 < b.values.size && vOut < b.values.size &&
        vPtr != 0 && v32 != 0 && v32 != vPtr &&
        hasCapFieldDS P b 0 0 &&
        pl0.base == .capabilityTarget 0 && projFieldIs pl0.path 0 &&
        sconstIntIs P c32 32 &&
        isPtrOffsetBytesN P offN && callArgsIs argsOff effsOff [vPtr, v32] &&
        ro.value == vOut
      | _, _ => false
    | none => false
  | none => false

/-- Check N function `core::abi::Bytes::span#ref` (projection returning `ref MemSlice<u8>`). -/
def nBytesSpanRefOk (P : Program) (gN : FuncId) : Bool :=
  isProjection P gN &&
  match bodyOf P gN with
  | some b =>
    simpleBody P b 1 [0] && b.blocks.size == 2 &&
    match b.blocks[0]?, b.blocks[1]? with
    | some blk, some blk1 =>
      blk.params.isEmpty && blk1.params.isEmpty &&
      match blk.statements.toList, blk.terminator, blk1.statements.toList, blk1.terminator with
      | [⟨_, .define vPtr (.call _ ppN argsPP effsPP)⟩,
         ⟨_, .define vLen (.load pl1 _)⟩,
         ⟨_, .define vSl (.call _ frpN argsFrp effsFrp)⟩],
        .yield yv res,
        [⟨_, .«end» acc⟩], .return none =>
        vPtr < b.values.size && vLen < b.values.size && vSl < b.values.size &&
        vPtr != 0 && vLen != 0 && vLen != vPtr && vSl != 0 &&
        hasCapFieldDS P b 0 1 &&
        nPayloadPtrOk P ppN && callArgsIs argsPP effsPP [0] &&
        pl1.base == .capabilityTarget 0 && projFieldIs pl1.path 1 &&
        memSliceFromRawPartsRefOk P frpN && callArgsIs argsFrp effsFrp [vPtr, vLen] &&
        yv.value == vSl && res.block == 1 && res.args.isEmpty && acc == vSl
      | _, _, _, _ => false
    | _, _ => false
  | none => false

/-- Check N function `<usize as WrappingMul<usize>>::wrapping_mul`. -/
def nWrappingMulOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 2 [] && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vOut (.call _ mulN argsM effsM)⟩], .return (some ro) =>
        vOut < b.values.size && ro.value == vOut &&
        callArgsIs argsM effsM [0, 1] &&
        match P.funcs[mulN]? with
        | some fn =>
          match fn.kind with
          | .intrinsic (.numeric (.binary (.mul .wrapping))) ps res _ =>
            ps.size == 2 && P.types[ps[0]!]?.isSome && P.types[ps[1]!]?.isSome &&
            isIntTy P (unwrapViewTy P ps[0]!) 256 false &&
            isIntTy P (unwrapViewTy P ps[1]!) 256 false &&
            isIntTy P res 256 false
          | _ => false
        | none => false
      | _, _ => false
    | none => false
  | none => false

/-- Check N function `core::ptr::elem<u8>`. -/
def nElemOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 2 [] && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v1 (.const c1)⟩,
         ⟨_, .define vIdx (.forward fIdx)⟩,
         ⟨_, .define vMul (.call _ mulN argsM effsM)⟩,
         ⟨_, .define vOut (.call _ offN argsO effsO)⟩],
        .return (some ro) =>
        v1 < b.values.size && vIdx < b.values.size && vMul < b.values.size && vOut < b.values.size &&
        v1 != 0 && v1 != 1 && vIdx != 0 && vIdx != v1 && vMul != 0 &&
        sconstIntIs P c1 1 && fIdx.value == 1 &&
        nWrappingMulOk P mulN && callArgsIs argsM effsM [vIdx, v1] &&
        isPtrOffsetBytesN P offN && callArgsIs argsO effsO [0, vMul] &&
        ro.value == vOut
      | _, _ => false
    | none => false
  | none => false

/-- Check N function `core::ptr::index_out_of_bounds` (calls `PanicCode(50)`). -/
def nIndexOobOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 0 [] && b.blocks.size == 1 &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define v50 (.const c50)⟩,
         ⟨_, .define _ (.call _ panicN argsP effsP)⟩],
        .unreachable =>
        v50 < b.values.size && sconstIntIs P c50 50 &&
        callArgsIs argsP effsP [v50] &&
        builtinIs P panicN .PanicCode (fun ps => match ps.toList with
          | [pty] => (wordTy? P pty).isSome
          | _ => false)
      | _, _ => false
    | none => false
  | none => false

/-- Check N function `core::ptr::MemSlice<u8>::ptr_at`. -/
def nPtrAtOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 2 [0] && b.blocks.size == 4 &&
    match b.blocks[0]?, b.blocks[2]?, b.blocks[3]? with
    | some blk0, some blk2, some blk3 =>
      blk0.params.isEmpty && blk2.params.isEmpty && blk3.params.isEmpty &&
      (match blk0.statements.toList, blk0.terminator with
       | [⟨_, .define vIdx (.forward fIdx)⟩,
          ⟨_, .define vLen (.load pl1 _)⟩,
          ⟨_, .define vCmp (.binary (.comp .gtEq) lhs rhs)⟩],
         .branch cond _ elseT =>
         vIdx < b.values.size && vLen < b.values.size && vCmp < b.values.size &&
         vIdx != 0 && vIdx != 1 && vLen != 0 && vLen != 1 && vLen != vIdx &&
         vCmp != 0 && vCmp != 1 &&
         fIdx.value == 1 && hasCapFieldDS P b 0 1 &&
         pl1.base == .capabilityTarget 0 && projFieldIs pl1.path 1 &&
         lhs.value == vIdx && rhs.value == vLen &&
         isU256Val P b vIdx &&
         cond.value == vCmp && elseT.block == 2 && elseT.args.isEmpty
       | _, _ => false) &&
      (match blk2.statements.toList, blk2.terminator with
       | [⟨_, .define vU1 (.const cU1)⟩, ⟨_, .define vU2 (.forward fU)⟩], .goto tgt =>
         vU1 < b.values.size && vU2 < b.values.size &&
         vU1 != 0 && vU1 != 1 && vU2 != 0 && vU2 != 1 &&
         sconstUnitIs cU1 && fU.value == vU1 && tgt.block == 3 && tgt.args.isEmpty
       | _, _ => false) &&
      (match blk3.statements.toList, blk3.terminator with
       | [⟨_, .define vPtr (.load pl0 _)⟩,
          ⟨_, .define vOut (.call _ elemN argsE effsE)⟩],
         .return (some ro) =>
         vPtr < b.values.size && vOut < b.values.size &&
         vPtr != 1 && hasCapFieldDS P b 0 0 &&
         pl0.base == .capabilityTarget 0 && projFieldIs pl0.path 0 &&
         nElemOk P elemN && callArgsIs argsE effsE [vPtr, 1] &&
         ro.value == vOut
       | _, _ => false)
    | _, _, _ => false
  | none => false

/-- Check N function `core::ptr::MemSlice<u8>::get`. -/
def nMemSliceGetOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 2 [0] && b.blocks.size == 4 &&
    match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[3]? with
    | some blk0, some blk1, some blk2, some blk3 =>
      blk0.params.isEmpty && blk1.params.isEmpty && blk2.params.isEmpty && blk3.params.isEmpty &&
      (match blk0.statements.toList, blk0.terminator with
       | [⟨_, .define vIdx (.forward fIdx)⟩,
          ⟨_, .define vLen (.load pl1 _)⟩,
          ⟨_, .define vCmp (.binary (.comp .gtEq) lhs rhs)⟩],
         .branch cond thenT elseT =>
         vIdx < b.values.size && vLen < b.values.size && vCmp < b.values.size &&
         vIdx != 0 && vIdx != 1 && vLen != 0 && vLen != 1 && vLen != vIdx &&
         vCmp != 0 && vCmp != 1 &&
         fIdx.value == 1 && hasCapFieldDS P b 0 1 &&
         pl1.base == .capabilityTarget 0 && projFieldIs pl1.path 1 &&
         lhs.value == vIdx && rhs.value == vLen &&
         isU256Val P b vIdx &&
         cond.value == vCmp && thenT.block == 1 && thenT.args.isEmpty && elseT.block == 2 && elseT.args.isEmpty
       | _, _ => false) &&
      (match blk1.statements.toList, blk1.terminator with
       | [⟨_, .define vNone (.enumMake _ 0 fs)⟩], .return (some ro) =>
         vNone < b.values.size && fs.isEmpty && ro.value == vNone
       | _, _ => false) &&
      (match blk2.statements.toList, blk2.terminator with
       | [⟨_, .define vU1 (.const cU1)⟩, ⟨_, .define vU2 (.forward fU)⟩], .goto tgt =>
         vU1 < b.values.size && vU2 < b.values.size &&
         vU1 != 0 && vU1 != 1 && vU2 != 0 && vU2 != 1 &&
         sconstUnitIs cU1 && fU.value == vU1 && tgt.block == 3 && tgt.args.isEmpty
       | _, _ => false) &&
      (match blk3.statements.toList, blk3.terminator with
       | [⟨_, .define vPtr (.call _ ptrAtN argsP effsP)⟩,
          ⟨_, .define vByte (.load plD _)⟩,
          ⟨_, .define vSome (.enumMake _ 1 fs)⟩],
         .return (some ro) =>
         vPtr < b.values.size && vByte < b.values.size && vSome < b.values.size &&
         nPtrAtOk P ptrAtN && callArgsIs argsP effsP [0, 1] &&
         plD.base == .deref vPtr && plD.path.isEmpty &&
         (match b.values[vPtr]? with
          | some vi =>
            match P.types[vi.ty]? with
            | some ti => match ti.kind with
              | .ptr pty .memory =>
                plD.ty == pty &&
                match P.types[pty]? with
                | some pi => (pi.kind == .int 8 false) && (pi.memory.map (·.size) == some 1)
                | none => false
              | _ => false
            | none => false
          | none => false) &&
         (match fs.toList with | [f0] => f0.value == vByte | _ => false) &&
         ro.value == vSome
       | _, _ => false)
    | _, _, _, _ => false
  | none => false

/-- Check N function `core::ptr::MemSlice<u8>::byte_at`. -/
def nMemSliceByteAtOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 2 [0] && b.blocks.size == 4 &&
    match b.blocks[0]?, b.blocks[1]?, b.blocks[2]?, b.blocks[3]? with
    | some blk0, some blk1, some blk2, some blk3 =>
      blk0.params.isEmpty && blk1.params.isEmpty && blk2.params.isEmpty && blk3.params.isEmpty &&
      (match blk0.statements.toList, blk0.terminator with
       | [⟨_, .define vOpt (.call _ getN argsG effsG)⟩],
         .matchEnum mv _ cases none =>
         vOpt < b.values.size && mv.value == vOpt &&
         (match b.values[vOpt]? with
          | some vi => P.types[vi.ty]?.isSome
          | none => false) &&
         nMemSliceGetOk P getN && callArgsIs argsG effsG [0, 1] &&
         (match cases.toList with
          | [c1, c0] =>
            c1.variant == 1 && c1.target.block == 2 && c1.target.args.isEmpty &&
            c0.variant == 0 && c0.target.block == 3 && c0.target.args.isEmpty
          | _ => false) &&
         (match blk2.statements.toList, blk2.terminator, blk1.statements.toList, blk1.terminator with
          | [⟨_, .define vB0 (.projectValue pv0 pth)⟩,
             ⟨_, .define vB1 (.forward f1)⟩,
             ⟨_, .define vB2 (.forward f2)⟩],
            .goto tgt,
            [], .return (some ro) =>
            vB0 < b.values.size && vB1 < b.values.size && vB2 < b.values.size &&
            pv0.value == vOpt && pth == #[.variantField 1 0] &&
            f1.value == vB0 && f2.value == vB1 &&
            tgt.block == 1 && tgt.args.isEmpty && ro.value == vB2
          | _, _, _, _ => false)
       | _, _ => false) &&
      (match blk3.statements.toList, blk3.terminator with
       | [⟨_, .define _ (.call _ oobN argsO effsO)⟩], .unreachable =>
         argsO.isEmpty && effsO.isEmpty && nIndexOobOk P oobN
       | _, _ => false)
    | _, _, _, _ => false
  | none => false

/-- Check N function `core::abi::Bytes::byte_at`. -/
def nBytesByteAtOk (P : Program) (gN : FuncId) : Bool :=
  match bodyOf P gN with
  | some b =>
    simpleBody P b 2 [0] && b.blocks.size == 1 &&
    (match b.values[0]? with
     | some vi0 => match P.types[vi0.ty]? with
       | some ti0 => match ti0.kind with | .capability _ _ => true | _ => false
       | none => false
     | none => false) &&
    match b.blocks[0]? with
    | some blk =>
      blk.params.isEmpty &&
      match blk.statements.toList, blk.terminator with
      | [⟨_, .define vRef (.call _ spanN argsSp effsSp)⟩,
         ⟨_, .define vView (.makeView plV .read)⟩,
         ⟨_, .define vRes (.call _ baN argsBa effsBa)⟩,
         ⟨_, .«end» acc⟩],
        .return (some ro) =>
        vRef < b.values.size && vView < b.values.size && vRes < b.values.size &&
        vRef != 0 && vRef != 1 && vView != 0 && vView != 1 && vView != vRef &&
        vRes != vRef &&
        nBytesSpanRefOk P spanN && callArgsIs argsSp effsSp [0] &&
        plV.base == .capabilityTarget vRef && plV.path.isEmpty &&
        (match b.values[vRef]? with
         | some vi => match P.types[vi.ty]? with
           | some ti => match ti.kind with
             | .capability _ tgt => tgt == plV.ty && !capTy P tgt
             | _ => false
           | none => false
         | none => false) &&
        nMemSliceByteAtOk P baN && callArgsIs argsBa effsBa [vView, 1] &&
        acc == vRef && ro.value == vRes
      | _, _ => false
    | none => false
  | none => false

/-- Top-level whole-function recognizer for `core::abi::Bytes::byte_at`. -/
def bytesByteAtRecOk (P : Program) (U : HModule) (r : FnRec) : Bool :=
  match r.origin, r.params, r.ret with
  | .body fid [.snap .dynString, .word 256 false] false,
    [⟨.param 0, .snap .dynString⟩, ⟨.param 1, .word 256 false⟩],
    .word 8 false =>
    nBytesByteAtOk P fid && uBytesByteAtOk U r.symbol
  | _, _, _ => false

theorem bytesByteAtRecOk_body {P : Program} {U : HModule} {r : FnRec} (h : bytesByteAtRecOk P U r = true) :
    ∃ f func owner proj dimpl res body,
      r.func? = some f ∧ P.funcs[f]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  unfold bytesByteAtRecOk at h
  generalize horig : r.origin = orig at h
  generalize hparams : r.params = ps at h
  generalize hret : r.ret = rt at h
  split at h; swap; · cases h
  rename_i fid
  simp only [Bool.and_eq_true] at h
  obtain ⟨hn, _⟩ := h
  unfold nBytesByteAtOk at hn
  cases hb : bodyOf P fid with
  | none => rw [hb] at hn; cases hn
  | some b =>
    obtain ⟨fn, owner, proj, dimpl, res, hfn, hfk⟩ := bodyOf_func_kind hb
    exact ⟨fid, fn, owner, proj, dimpl, res, b, by simp [FnRec.func?, horig], hfn, hfk⟩

/-! ## Section 4: U-side Simulation Lemmas -/

private theorem uPayloadPtr_sound {S : HSection} {I : ExecutionEnv} {g : String}
    {blk off len enc : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : uPayloadPtrOk S.module g = true) (hoff : off + 32 < 2 ^ 256)
    (hrun : ExecFunc S I g [.agg [.ptr blk off, .int 256 len, .int 256 enc]] st o) :
    o = .ret [.ptr blk (off + 32)] st := by
  unfold uPayloadPtrOk at hok
  cases hf : S.module.func? g with
  | none => rw [hf] at hok; cases hok
  | some f =>
    rw [hf] at hok; dsimp only at hok
    cases hp : f.params with
    | nil => rw [hp] at hok; simp at hok
    | cons pa pt =>
      cases pt with
      | cons _ _ => rw [hp] at hok; simp at hok
      | nil =>
        rcases pa with ⟨p0, t0⟩
        cases hb0 : f.blocks.head? with
        | none => rw [hp, hb0] at hok; simp at hok
        | some b0 =>
          rw [hp, hb0] at hok; dsimp only at hok
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
          obtain ⟨⟨⟨_, hb0p⟩, hb0b⟩, hrest⟩ := hok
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
                next vPtr p0' vOut vPtr' vOut' h1b h1t =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hb1s
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb1s
                obtain ⟨env0, hp0, hblks0⟩ := execFunc_enter_1 hf hp hb0 hrun
                obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
                rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
                have hblks1 := hblocks_jump_next_ds ht0 hres0
                obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                rw [h1b] at hbm1
                obtain ⟨env1, hbv1, hbm1'⟩ := hbody_step_ok_ds hbm1 (by simp [stepInst, evalOp, hp0]; exact ⟨rfl, rfl⟩)
                have he1 := bindVals_one_eq hbv1; subst he1
                obtain ⟨env2, hbv2, hbm2⟩ := hbody_step_ok_ds hbm1' (by
                  simp [stepInst, evalOp, Fe.Sonatina.H.binVal, Fe.Sonatina.H.Val.isScalar,
                    Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.ptrBin]
                  have hm : (off + 32) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = off + 32 :=
                    Nat.mod_eq_of_lt (by omega)
                  rw [hm]; exact ⟨rfl, rfl⟩)
                have he2 := bindVals_one_eq hbv2; subst he2
                have h1eq := hbody_nil_eq hbm2; subst h1eq
                exact hblocks_ret_vals_ds h1t (by simp [evalOp]) hres1
            | _ => rw [ht0] at hrest; cases hrest
          | _ => rw [ht0] at hrest; cases hrest

private theorem uWrappingMul_sound {S : HSection} {I : ExecutionEnv} {g : String}
    {idx : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : uWrappingMulOk S.module g = true) (hidx : idx < 2 ^ 256)
    (hrun : ExecFunc S I g [.int 256 idx, .int 256 1] st o) :
    o = .ret [.int 256 idx] st := by
  unfold uWrappingMulOk at hok
  cases hf : S.module.func? g with
  | none => rw [hf] at hok; cases hok
  | some f =>
    rw [hf] at hok; dsimp only at hok
    generalize hp : f.params = ps at hok
    generalize hb0 : f.blocks.head? = mh at hok
    split at hok; swap; · cases hok
    rename_i p0 p1 b0
    simp only [Bool.and_eq_true, bne_iff_ne, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨hne, hb0p⟩, hb0b⟩, hrest⟩ := hok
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
          next vOut p0a p1a vOut' h1b h1t =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hb1s
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb1s
          obtain ⟨env0, hp0, hp1, hblks0⟩ := execFunc_enter_2 hf hp hne hb0 hrun
          obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
          rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
          have hblks1 := hblocks_jump_next_ds ht0 hres0
          obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
          rw [h1b] at hbm1
          obtain ⟨env1, hbv1, hbm1'⟩ := hbody_step_ok_ds hbm1 (by
            simp only [stepInst, evalOp, hp0, hp1, Fe.Sonatina.H.binVal, Fe.Sonatina.H.Val.isScalar,
              Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.generic, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap,
              bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            have hm : ((idx : Int) * ((1 : Nat) : Int) % 2 ^ 256).toNat = idx := by omega
            rw [hm])
          have he1 := bindVals_one_eq hbv1; subst he1
          have h1eq := hbody_nil_eq hbm1'; subst h1eq
          exact hblocks_ret_vals_ds h1t (by simp [evalOp]) hres1
      | _ => rw [ht0] at hrest; cases hrest
    | _ => rw [ht0] at hrest; cases hrest

private theorem uElem_sound {S : HSection} {I : ExecutionEnv} {g : String}
    {blk base idx : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : uElemOk S.module g = true) (hidx : idx < 2 ^ 256) (hsum : base + idx < 2 ^ 256)
    (hrun : ExecFunc S I g [.ptr blk base, .int 256 idx] st o) :
    o = .ret [.ptr blk (base + idx)] st := by
  unfold uElemOk at hok
  cases hf : S.module.func? g with
  | none => rw [hf] at hok; cases hok
  | some f =>
    rw [hf] at hok; dsimp only at hok
    generalize hp : f.params = ps at hok
    generalize hb0 : f.blocks.head? = mh at hok
    split at hok; swap; · cases hok
    rename_i p0 p1 b0
    simp only [Bool.and_eq_true, bne_iff_ne, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨hne, hb0p⟩, hb0b⟩, hrest⟩ := hok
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
          next vOff gMul p1' vOut p0' vOff' vOut' h1b h1t =>
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hb1s
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hneOff⟩, rfl⟩, rfl⟩, hmulOk⟩ := hb1s
          obtain ⟨env0, hp0, hp1, hblks0⟩ := execFunc_enter_2 hf hp hne hb0 hrun
          obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
          rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
          have hblks1 := hblocks_jump_next_ds ht0 hres0
          obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
          rw [h1b] at hbm1
          obtain ⟨oM, hcm, hcontM⟩ := hbody_call_out_ds hbm1 (by simp [evalOp, hp1]; rfl)
          have hcmEq := uWrappingMul_sound hmulOk hidx hcm
          subst hcmEq
          obtain ⟨env1, hbv1, hbm1'⟩ := hcontM
          have he1 := bindVals_one_eq hbv1; subst he1
          obtain ⟨env2, hbv2, hbm2⟩ := hbody_step_ok_ds hbm1' (by
            simp [stepInst, evalOp, insert_ne hneOff, hp0, Fe.Sonatina.H.binVal,
              Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits,
              Fe.Sonatina.H.ptrBin]
            have hm : (base + idx) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = base + idx :=
              Nat.mod_eq_of_lt (by omega)
            rw [hm]; exact ⟨rfl, rfl⟩)
          have he2 := bindVals_one_eq hbv2; subst he2
          have h1eq := hbody_nil_eq hbm2; subst h1eq
          exact hblocks_ret_vals_ds h1t (by simp [evalOp]) hres1
      | _ => rw [ht0] at hrest; cases hrest
    | _ => rw [ht0] at hrest; cases hrest

private theorem uIndexOob_sound {S : HSection} {I : ExecutionEnv} {g : String}
    {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : uIndexOobOk S.module g = true) (hrun : ExecFunc S I g [] st o) :
    o = .halt (.ends (.error (.revert (panicData 50)))) := by
  unfold uIndexOobOk at hok
  cases hf : S.module.func? g with
  | none => rw [hf] at hok; cases hok
  | some f =>
    rw [hf] at hok; dsimp only at hok
    generalize hp : f.params = ps at hok
    generalize hb0 : f.blocks.head? = mh at hok
    split at hok; swap; · cases hok
    rename_i b0
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain ⟨⟨hb0p, hb0b⟩, hrest⟩ := hok
    cases ht0 : b0.term with
    | base bt0 =>
      cases bt0 with
      | jump bid1 =>
        rw [ht0] at hrest; dsimp only at hrest
        cases hb1 : f.block? bid1 with
        | none => rw [hb1] at hrest; cases hrest
        | some b1 =>
          rw [hb1] at hrest; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest
          obtain ⟨⟨hb1p, hb1b⟩, ht1⟩ := hrest
          split at ht1; swap; · cases ht1
          next _ sel _ htm1 =>
          simp only [beq_iff_eq] at ht1; subst ht1
          have hblks0 := execFunc_enter_0 hf hp hb0 hrun
          obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
          rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
          have hblks1 := hblocks_jump_next_ds ht0 hres0
          obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
          rw [hb1b] at hbm1; have h1eq := hbody_nil_eq hbm1; subst h1eq
          rw [htm1] at hres1
          rcases hres1 with ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨out, ht, ho⟩
          · simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht
          · simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht
          · simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
              Fe.Sonatina.H.Val.word, revertWordData_panic] at ht
            subst ht; exact ho
      | _ => rw [ht0] at hrest; cases hrest
    | _ => rw [ht0] at hrest; cases hrest

private theorem uPtrAt_sound {S : HSection} {I : ExecutionEnv} {g slName : String}
    {objBlk blk base len idx : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : uPtrAtOk S.module g slName = true)
    (hsl : S.module.structs.lookup slName = some [.int 256, .int 256])
    (hobj : ObjBlock st objBlk 64)
    (hwr0 : (st.cellsAt objBlk 0 32).all MByte.written = true)
    (hwr1 : (st.cellsAt objBlk 32 32).all MByte.written = true)
    (hld0 : st.load objBlk 0 (.int 256) = some (.ptr blk base))
    (hld1 : st.load objBlk 32 (.int 256) = some (.int 256 len))
    (hlt : idx < len) (hlen : len < 2 ^ 256) (hsum : base + idx < 2 ^ 256)
    (hrun : ExecFunc S I g [.ptr objBlk 0, .int 256 idx] st o) :
    o = .ret [.ptr blk (base + idx)] st := by
  have hidx : idx < 2 ^ 256 := Nat.lt_trans hlt hlen
  obtain ⟨ob, hob, _, hobsz, _, _⟩ := hobj
  have hrange0 : st.range (.ptr objBlk 0) 32 = some (.at objBlk 0) := by
    simp [Fe.Sonatina.H.State.range, hob, hobsz]
  have hrange1 : st.range (.ptr objBlk 32) 32 = some (.at objBlk 32) := by
    simp [Fe.Sonatina.H.State.range, hob, hobsz]
  have hgep0 : Fe.Sonatina.H.gepOffset S.module.structs st.word (.ptr (.struct slName))
      [.int 256 0, .int 256 0] = some 0 := by
    simp [Fe.Sonatina.H.gepOffset, Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hsl,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
  have hgep1 : Fe.Sonatina.H.gepOffset S.module.structs st.word (.ptr (.struct slName))
      [.int 256 0, .int 256 1] = some 32 := by
    simp [Fe.Sonatina.H.gepOffset, Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hsl,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
  unfold uPtrAtOk at hok
  cases hf : S.module.func? g with
  | none => rw [hf] at hok; cases hok
  | some f =>
    rw [hf] at hok; dsimp only at hok
    generalize hp : f.params = ps at hok
    generalize hb0 : f.blocks.head? = mh at hok
    split at hok; swap; · cases hok
    rename_i p0 s0 p1 b0
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨⟨rfl, hne⟩, hb0p⟩, hb0b⟩, hrest⟩ := hok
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
          next vLenRef _ s1 p0a vLen vLenRef' vLt p1a vLen' vNz vLt' vNz' bidOob bid3 h1b h1t =>
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb1s
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hlr0⟩, hlr1⟩, rfl⟩, hl0⟩, hl1⟩, rfl⟩, hlt0⟩, hlt1⟩, rfl⟩, hnz0⟩, hnz1⟩, rfl⟩, hrest3⟩ := hb1s
          cases hb3 : f.block? bid3 with
          | none => rw [hb3] at hrest3; cases hrest3
          | some b3 =>
            rw [hb3] at hrest3; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest3
            obtain ⟨⟨hb3p, hb3b⟩, hrest3t⟩ := hrest3
            cases ht3 : b3.term with
            | base bt3 =>
              cases bt3 with
              | jump bid4 =>
                rw [ht3] at hrest3t; dsimp only at hrest3t
                cases hb4 : f.block? bid4 with
                | none => rw [hb4] at hrest3t; cases hrest3t
                | some b4 =>
                  rw [hb4] at hrest3t; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest3t
                  obtain ⟨hb4p, hb4s⟩ := hrest3t
                  split at hb4s; swap; · cases hb4s
                  next vPtrRef _ s4 p0b vPtr vPtrRef' vOut gElem vPtr' p1b vOut' h4b h4t =>
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb4s
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hpr1⟩, rfl⟩, hp1n⟩, rfl⟩, rfl⟩, helemOk⟩ := hb4s
                  obtain ⟨env0, hp0, hp1, hblks0⟩ := execFunc_enter_2 hf hp hne hb0 hrun
                  obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
                  rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
                  have hblks1 := hblocks_jump_next_ds ht0 hres0
                  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                  rw [h1b] at hbm1
                  obtain ⟨env1, hbv1, hbm1_1⟩ := hbody_step_ok_ds hbm1 (by
                    simp [stepInst, evalOp, hp0, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.HSection.ctx, hgep1]; exact ⟨rfl, rfl⟩)
                  have he1 := bindVals_one_eq hbv1; subst he1
                  obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1 (by
                    simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.HSection.ctx,
                      Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeOf, hrange1, hwr1, Fe.Sonatina.H.State.loadTy, hld1,
                      show (256 : Nat) ∈ Fe.Sonatina.H.widths by decide]; exact ⟨rfl, rfl⟩)
                  have he2 := bindVals_one_eq hbv2; subst he2
                  obtain ⟨env3, hbv3, hbm1_3⟩ := hbody_step_ok_ds hbm1_2 (by
                    simp [stepInst, evalOp, insert_ne hl1, insert_ne hlr1, hp1,
                      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
                      Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, hlt]; exact ⟨rfl, rfl⟩)
                  have he3 := bindVals_one_eq hbv3; subst he3
                  obtain ⟨env4, hbv4, hbm1_4⟩ := hbody_step_ok_ds hbm1_3 (by
                    simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
                      Fe.Sonatina.H.Val.word]; exact ⟨rfl, rfl⟩)
                  have he4 := bindVals_one_eq hbv4; subst he4
                  have h1eq := hbody_nil_eq hbm1_4; subst h1eq
                  have hblks3 := hblocks_br_next_ds (cond := false) h1t (by simp [evalOp]) hres1
                  simp only [Bool.false_eq_true, ↓reduceIte] at hblks3
                  obtain ⟨bo3, hbm3, hres3⟩ := hblocks_step_body hb3 hb3p hblks3
                  rw [hb3b] at hbm3; have h3eq := hbody_nil_eq hbm3; subst h3eq
                  have hblks4 := hblocks_jump_next_ds ht3 hres3
                  obtain ⟨bo4, hbm4, hres4⟩ := hblocks_step_body hb4 hb4p hblks4
                  rw [h4b] at hbm4
                  have hp0_4 : ((((env0.insert vLenRef' (.ptr objBlk 32)).insert vLen' (.int 256 len)).insert vLt' (.int 1 1)).insert vNz' (.int 1 0))[p0b]? = some (.ptr objBlk 0) := by
                    rw [insert_ne hnz0, insert_ne hlt0, insert_ne hl0, insert_ne hlr0, hp0]
                  have hp1_4 : ((((env0.insert vLenRef' (.ptr objBlk 32)).insert vLen' (.int 256 len)).insert vLt' (.int 1 1)).insert vNz' (.int 1 0))[p1b]? = some (.int 256 idx) := by
                    rw [insert_ne hnz1, insert_ne hlt1, insert_ne hl1, insert_ne hlr1, hp1]
                  obtain ⟨env5, hbv5, hbm4_1⟩ := hbody_step_ok_ds hbm4 (by
                    simp [stepInst, evalOp, hp0_4, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.HSection.ctx, hgep0]; exact ⟨rfl, rfl⟩)
                  have he5 := bindVals_one_eq hbv5; subst he5
                  obtain ⟨env6, hbv6, hbm4_2⟩ := hbody_step_ok_ds hbm4_1 (by
                    simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.HSection.ctx,
                      Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeOf, hrange0, hwr0, Fe.Sonatina.H.State.loadTy, hld0,
                      show (256 : Nat) ∈ Fe.Sonatina.H.widths by decide]; exact ⟨rfl, rfl⟩)
                  have he6 := bindVals_one_eq hbv6; subst he6
                  obtain ⟨oE, hce, hcontE⟩ := hbody_call_out_ds hbm4_2 (by
                    simp [evalOp, insert_ne hp1n, insert_ne hpr1, hp1_4]; rfl)
                  have hceEq := uElem_sound helemOk hidx hsum hce
                  subst hceEq
                  obtain ⟨env7, hbv7, hbm4_3⟩ := hcontE
                  have he7 := bindVals_one_eq hbv7; subst he7
                  have h4eq := hbody_nil_eq hbm4_3; subst h4eq
                  exact hblocks_ret_vals_ds h4t (by simp [evalOp]) hres4
              | _ => rw [ht3] at hrest3t; cases hrest3t
            | _ => rw [ht3] at hrest3t; cases hrest3t
      | _ => rw [ht0] at hrest; cases hrest
    | _ => rw [ht0] at hrest; cases hrest

private theorem uMemSliceGet_sound {S : HSection} {I : ExecutionEnv} {G : W} {s : InterpState} {w : World}
    {g slName : String} {objBlk : Nat} {e : HeapEntry} {off len idx : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : uMemSliceGetOk S.module g slName = true)
    (hsl : S.module.structs.lookup slName = some [.int 256, .int 256])
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hobj : ObjBlock st objBlk 64)
    (hwr0 : (st.cellsAt objBlk 0 32).all MByte.written = true)
    (hwr1 : (st.cellsAt objBlk 32 32).all MByte.written = true)
    (hld0 : st.load objBlk 0 (.int 256) = some (.ptr e.block (off + 32)))
    (hld1 : st.load objBlk 32 (.int 256) = some (.int 256 len))
    (hlen : len < 2 ^ 256) (_hidx : idx < 2 ^ 256)
    (hfit : idx < len → off + 32 + idx + 1 ≤ e.len ∧ off + 32 + idx < 2 ^ 256 ∧
      Written G e.block (off + 32 + idx))
    (hrun : ExecFunc S I g [.ptr objBlk 0, .int 256 idx] st o) :
    (idx < len → ∃ tb, o = .ret [.agg [.int tb 1, .agg [.int 8 (w.memory.get! (e.addr + (off + 32 + idx))).toNat]]] st) ∧
    (len ≤ idx → ∃ tb, o = .ret [.agg [.int tb 0, .agg []]] st) := by
  obtain ⟨ob, hob, hobk, hobsz, hobby, hobpos⟩ := hobj
  have hrange1 : st.range (.ptr objBlk 32) 32 = some (.at objBlk 32) := by
    simp [Fe.Sonatina.H.State.range, hob, hobsz]
  have hgep1 : Fe.Sonatina.H.gepOffset S.module.structs st.word (.ptr (.struct slName))
      [.int 256 0, .int 256 1] = some 32 := by
    simp [Fe.Sonatina.H.gepOffset, Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hsl,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
  unfold uMemSliceGetOk at hok
  cases hf : S.module.func? g with
  | none => rw [hf] at hok; cases hok
  | some f =>
    rw [hf] at hok; dsimp only at hok
    generalize hp : f.params = ps at hok
    generalize hb0 : f.blocks.head? = mh at hok
    split at hok; swap; · cases hok
    rename_i p0 s0 p1 b0
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨⟨rfl, hne⟩, hb0p⟩, hb0b⟩, hrest⟩ := hok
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
          next vLenRef _ s1 p0a vLen vLenRef' vLt p1a vLen' vNz vLt' vNz' bidNone bid3 h1b h1t =>
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb1s
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hlr0⟩, hlr1⟩, rfl⟩, hl0⟩, hl1⟩, rfl⟩, hlt0⟩, hlt1⟩, rfl⟩, hnz0⟩, hnz1⟩, rfl⟩, hrestN⟩ := hb1s
          cases hbN : f.block? bidNone with
          | none => rw [hbN] at hrestN; cases hrestN
          | some bNone =>
            cases hb3 : f.block? bid3 with
            | none => rw [hbN, hb3] at hrestN; cases hrestN
            | some b3 =>
              rw [hbN, hb3] at hrestN; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrestN
              obtain ⟨⟨⟨⟨hbNp, hb3p⟩, hb3b⟩, hNoneOk⟩, hrest3t⟩ := hrestN
              obtain ⟨env0, hp0, hp1, hblks0⟩ := execFunc_enter_2 hf hp hne hb0 hrun
              obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
              rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
              have hblks1 := hblocks_jump_next_ds ht0 hres0
              obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
              rw [h1b] at hbm1
              obtain ⟨env1, hbv1, hbm1_1⟩ := hbody_step_ok_ds hbm1 (by
                simp [stepInst, evalOp, hp0, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.HSection.ctx, hgep1]; exact ⟨rfl, rfl⟩)
              have he1 := bindVals_one_eq hbv1; subst he1
              obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1 (by
                simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.HSection.ctx,
                  Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeOf, hrange1, hwr1, Fe.Sonatina.H.State.loadTy, hld1,
                  show (256 : Nat) ∈ Fe.Sonatina.H.widths by decide]; exact ⟨rfl, rfl⟩)
              have he2 := bindVals_one_eq hbv2; subst he2
              constructor
              · intro hlt
                obtain ⟨env3, hbv3, hbm1_3⟩ := hbody_step_ok_ds hbm1_2 (by
                  simp [stepInst, evalOp, insert_ne hl1, insert_ne hlr1, hp1,
                    Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
                    Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, hlt]; exact ⟨rfl, rfl⟩)
                have he3 := bindVals_one_eq hbv3; subst he3
                obtain ⟨env4, hbv4, hbm1_4⟩ := hbody_step_ok_ds hbm1_3 (by
                  simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
                    Fe.Sonatina.H.Val.word]; exact ⟨rfl, rfl⟩)
                have he4 := bindVals_one_eq hbv4; subst he4
                have h1eq := hbody_nil_eq hbm1_4; subst h1eq
                have hblks3 := hblocks_br_next_ds (cond := false) h1t (by simp [evalOp]) hres1
                simp only [Bool.false_eq_true, ↓reduceIte] at hblks3
                cases ht3 : b3.term with
                | base bt3 =>
                  cases bt3 with
                  | jump bid4 =>
                    rw [ht3] at hrest3t; dsimp only at hrest3t
                    cases hb4 : f.block? bid4 with
                    | none => rw [hb4] at hrest3t; cases hrest3t
                    | some b4 =>
                      rw [hb4] at hrest3t; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest3t
                      obtain ⟨hb4p, hb4s⟩ := hrest3t
                      split at hb4s; swap; · cases hb4s
                      next vPtr gPtrAt p0b p1b vWord vPtr' vByte vWord' vSome _ enName vByte' vSome' h4b h4t =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hb4s
                      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hptrOk⟩ := hb4s
                      obtain ⟨bo3, hbm3, hres3⟩ := hblocks_step_body hb3 hb3p hblks3
                      rw [hb3b] at hbm3; have h3eq := hbody_nil_eq hbm3; subst h3eq
                      have hblks4 := hblocks_jump_next_ds ht3 hres3
                      obtain ⟨bo4, hbm4, hres4⟩ := hblocks_step_body hb4 hb4p hblks4
                      rw [h4b] at hbm4
                      have hp0_4 : ((((env0.insert vLenRef' (.ptr objBlk 32)).insert vLen' (.int 256 len)).insert vLt' (.int 1 1)).insert vNz' (.int 1 0))[p0b]? = some (.ptr objBlk 0) := by
                        rw [insert_ne hnz0, insert_ne hlt0, insert_ne hl0, insert_ne hlr0, hp0]
                      have hp1_4 : ((((env0.insert vLenRef' (.ptr objBlk 32)).insert vLen' (.int 256 len)).insert vLt' (.int 1 1)).insert vNz' (.int 1 0))[p1b]? = some (.int 256 idx) := by
                        rw [insert_ne hnz1, insert_ne hlt1, insert_ne hl1, insert_ne hlr1, hp1]
                      obtain ⟨hleLen, hsumLt, hwrByte⟩ := hfit hlt
                      obtain ⟨oP, hcp, hcontP⟩ := hbody_call_out_ds hbm4 (by simp [evalOp, hp0_4, hp1_4]; rfl)
                      have hcpEq := uPtrAt_sound hptrOk hsl ⟨ob, hob, hobk, hobsz, hobby, hobpos⟩
                        hwr0 hwr1 hld0 hld1 hlt hlen hsumLt hcp
                      subst hcpEq
                      obtain ⟨env5, hbv5, hbm4_1⟩ := hcontP
                      have he5 := bindVals_one_eq hbv5; subst he5
                      have hml := StRel.mloadBytes_stepInst (c := S.ctx) (I := I)
                        (env := ((((env0.insert vLenRef' (.ptr objBlk 32)).insert vLen' (.int 256 len)).insert vLt' (.int 1 1)).insert vNz' (.int 1 0)).insert vPtr' (.ptr e.block (off + 32 + idx)))
                        hrel he rfl (o := off + 32 + idx) (len := 1) (by decide) hleLen
                        (fun i hi => by cases i with | zero => simpa using hwrByte | succ _ => omega)
                        (ap := .var vPtr') (lp := .imm 256 1) (by simp [evalOp]) (by simp [evalOp])
                      have hbn : Fe.Sem.bytesNat (w.memory.readWithPadding (e.addr + (off + 32 + idx)) 1) =
                          (w.memory.get! (e.addr + (off + 32 + idx))).toNat := by
                        have hmem_fit : e.addr + (off + 32 + idx) + 1 ≤ w.memory.size := by
                          obtain ⟨_, hmem⟩ := hrel.heap.inMem e he; omega
                        exact bytesNat_read1 w.memory _ hmem_fit
                      rw [hbn] at hml
                      obtain ⟨env6, hbv6, hbm4_2⟩ := hbody_step_ok_ds hbm4_1 hml
                      have he6 := bindVals_one_eq hbv6; subst he6
                      have hbyteLt : (w.memory.get! (e.addr + (off + 32 + idx))).toNat < 256 := UInt8.toNat_lt _
                      obtain ⟨env7, hbv7, hbm4_3⟩ := hbody_step_ok_ds hbm4_2 (by
                        simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self,
                          Fe.Sonatina.H.castVal, Fe.Sonatina.H.Val.isScalar,
                          Fe.Sonatina.H.Ty.value, Fe.Sonatina.Ty.bits, Fe.Sonatina.CastOp.eval,
                          Fe.Sonatina.wrap, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
                          show (!Fe.Sonatina.H.widths.contains 8) = false by decide,
                          Bool.false_eq_true, ↓reduceIte]
                        have hbm : (((w.memory.get! (e.addr + (off + 32 + idx))).toNat : Int) % (2 ^ 8 : Int)).toNat =
                            (w.memory.get! (e.addr + (off + 32 + idx))).toNat := by omega
                        rw [hbm])
                      have he7 := bindVals_one_eq hbv7; subst he7
                      obtain ⟨hokE, hnxE, hnuE⟩ := Fe.Link2.stepInst_enumMake (ctx := S.ctx) (I := I)
                        (env := ((((((env0.insert vLenRef' (.ptr objBlk 32)).insert vLen' (.int 256 len)).insert vLt' (.int 1 1)).insert vNz' (.int 1 0)).insert vPtr' (.ptr e.block (off + 32 + idx))).insert vWord' (.int 256 (w.memory.get! (e.addr + (off + 32 + idx))).toNat)).insert vByte' (.int 8 (w.memory.get! (e.addr + (off + 32 + idx))).toNat))
                        (st := st) (name := enName) (variant := 1) (args := [.op (.var vByte')])
                      cases hbm4_3 with
                      | step hstE hbvE hrestE =>
                        obtain ⟨tb, hs', hm', rfl, rfl⟩ := hokE _ _ hstE
                        simp [Fe.Sonatina.H.evalAggArg, evalOp] at hm'; subst hm'
                        have he8 := bindVals_one_eq hbvE; subst he8
                        have h4eq := hbody_nil_eq hrestE; subst h4eq
                        exact ⟨tb, hblocks_ret_vals_ds h4t (by simp [evalOp]) hres4⟩
                      | exit hi => exact absurd hi (hnxE _)
                      | ub hi => exact absurd hi hnuE
                      | alloca ha _ _ _ _ _ => cases ha
                      | objAlloc ha _ _ _ _ _ => cases ha
                      | malloc ha _ _ _ _ _ _ _ => cases ha
                      | exhausted ha _ _ _ => cases ha
                      | call ha _ _ _ _ => cases ha
                      | callHalt ha _ _ => cases ha
                  | _ => rw [ht3] at hrest3t; cases hrest3t
                | _ => rw [ht3] at hrest3t; cases hrest3t
              · intro hge
                have hnotlt : ¬(idx < len) := Nat.not_lt.mpr hge
                obtain ⟨env3, hbv3, hbm1_3⟩ := hbody_step_ok_ds hbm1_2 (by
                  simp [stepInst, evalOp, insert_ne hl1, insert_ne hlr1, hp1,
                    Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
                    Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, hnotlt]; exact ⟨rfl, rfl⟩)
                have he3 := bindVals_one_eq hbv3; subst he3
                obtain ⟨env4, hbv4, hbm1_4⟩ := hbody_step_ok_ds hbm1_3 (by
                  simp [stepInst, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
                    Fe.Sonatina.H.Val.word]; exact ⟨rfl, rfl⟩)
                have he4 := bindVals_one_eq hbv4; subst he4
                have h1eq := hbody_nil_eq hbm1_4; subst h1eq
                have hblksN := hblocks_br_next_ds (cond := true) h1t (by simp [evalOp]) hres1
                simp only [↓reduceIte] at hblksN
                split at hNoneOk; swap; · cases hNoneOk
                next vNone _ enName vNone' hNb hNt =>
                simp only [beq_iff_eq] at hNoneOk; subst hNoneOk
                obtain ⟨boN, hbmN, hresN⟩ := hblocks_step_body hbN hbNp hblksN
                rw [hNb] at hbmN
                obtain ⟨hokE, hnxE, hnuE⟩ := Fe.Link2.stepInst_enumMake (ctx := S.ctx) (I := I)
                  (env := (((env0.insert vLenRef' (.ptr objBlk 32)).insert vLen' (.int 256 len)).insert vLt' (.int 1 0)).insert vNz' (.int 1 1))
                  (st := st) (name := enName) (variant := 0) (args := [])
                cases hbmN with
                | step hstE hbvE hrestE =>
                  obtain ⟨tb, hs', hm', rfl, rfl⟩ := hokE _ _ hstE
                  cases hm'
                  have he5 := bindVals_one_eq hbvE; subst he5
                  have hNeq := hbody_nil_eq hrestE; subst hNeq
                  exact ⟨tb, hblocks_ret_vals_ds hNt (by simp [evalOp]) hresN⟩
                | exit hi => exact absurd hi (hnxE _)
                | ub hi => exact absurd hi hnuE
                | alloca ha _ _ _ _ _ => cases ha
                | objAlloc ha _ _ _ _ _ => cases ha
                | malloc ha _ _ _ _ _ _ _ => cases ha
                | exhausted ha _ _ _ => cases ha
                | call ha _ _ _ _ => cases ha
                | callHalt ha _ _ => cases ha
      | _ => rw [ht0] at hrest; cases hrest
    | _ => rw [ht0] at hrest; cases hrest

private theorem uMemSliceByteAt_sound {S : HSection} {I : ExecutionEnv} {G : W} {s : InterpState} {w : World}
    {g slName : String} {objBlk : Nat} {e : HeapEntry} {off len idx : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : uMemSliceByteAtOk S.module g slName = true)
    (hsl : S.module.structs.lookup slName = some [.int 256, .int 256])
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hobj : ObjBlock st objBlk 64)
    (hwr0 : (st.cellsAt objBlk 0 32).all MByte.written = true)
    (hwr1 : (st.cellsAt objBlk 32 32).all MByte.written = true)
    (hld0 : st.load objBlk 0 (.int 256) = some (.ptr e.block (off + 32)))
    (hld1 : st.load objBlk 32 (.int 256) = some (.int 256 len))
    (hlen : len < 2 ^ 256) (hidx : idx < 2 ^ 256)
    (hfit : idx < len → off + 32 + idx + 1 ≤ e.len ∧ off + 32 + idx < 2 ^ 256 ∧
      Written G e.block (off + 32 + idx))
    (hrun : ExecFunc S I g [.ptr objBlk 0, .int 256 idx] st o) :
    (idx < len → o = .ret [.int 8 (w.memory.get! (e.addr + (off + 32 + idx))).toNat] st) ∧
    (len ≤ idx → o = .halt (.ends (.error (.revert (panicData 50))))) := by
  unfold uMemSliceByteAtOk at hok
  cases hf : S.module.func? g with
  | none => rw [hf] at hok; cases hok
  | some f =>
    rw [hf] at hok; dsimp only at hok
    generalize hp : f.params = ps at hok
    generalize hb0 : f.blocks.head? = mh at hok
    split at hok; swap; · cases hok
    rename_i p0 s0 p1 b0
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨⟨rfl, hne⟩, hb0p⟩, hb0b⟩, hrest⟩ := hok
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
          next vOpt _ gGet p0' p1' vTag _ vOpt' vTag' casesL h1b h1t =>
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb1s
          obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hneTag⟩, rfl⟩, hgetOk⟩, hcasesOk⟩ := hb1s
          split at hcasesOk; swap; · cases hcasesOk
          next _ bidSome _ bidNone =>
          cases hbS : f.block? bidSome with
          | none => rw [hbS] at hcasesOk; cases hcasesOk
          | some bSome =>
            cases hbN : f.block? bidNone with
            | none => rw [hbS, hbN] at hcasesOk; cases hcasesOk
            | some bNone =>
              rw [hbS, hbN] at hcasesOk
              simp only [Bool.and_eq_true, List.isEmpty_iff] at hcasesOk
              obtain ⟨⟨⟨hbSp, hbNp⟩, hSomeOk⟩, hNoneOk⟩ := hcasesOk
              obtain ⟨env0, hp0, hp1, hblks0⟩ := execFunc_enter_2 hf hp hne hb0 hrun
              obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
              rw [hb0b] at hbm0; have h0eq := hbody_nil_eq hbm0; subst h0eq
              have hblks1 := hblocks_jump_next_ds ht0 hres0
              obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
              rw [h1b] at hbm1
              obtain ⟨oG, hcg, hcontG⟩ := hbody_call_out_ds hbm1 (by simp [evalOp, hp0, hp1]; rfl)
              have hget := uMemSliceGet_sound hgetOk hsl hrel he hobj hwr0 hwr1 hld0 hld1 hlen hidx hfit hcg
              constructor
              · intro hlt
                obtain ⟨tb, hretEq⟩ := hget.1 hlt
                subst hretEq
                obtain ⟨env1, hbv1, hbm1_1⟩ := hcontG
                have he1 := bindVals_one_eq hbv1; subst he1
                obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1 (by
                  simp [stepInst, evalOp, Fe.Sonatina.H.Val.enumParts]; exact ⟨rfl, rfl⟩)
                have he2 := bindVals_one_eq hbv2; subst he2
                have h1eq := hbody_nil_eq hbm1_2; subst h1eq
                rw [h1t] at hres1
                have hblksS : ExecBlocks S I f ((env0.insert vOpt' (.agg [.int tb 1, .agg [.int 8 (w.memory.get! (e.addr + (off + 32 + idx))).toNat]])).insert vTag' (.int tb 1)) (some bid1) bidSome st o := by
                  rcases hres1 with ⟨d, ht, hd⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
                  · simp [stepTerm, evalOp, Fe.Sonatina.H.caseEval, Fe.Sonatina.H.scalarWord,
                      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
                    subst ht; exact hd
                  · simp [stepTerm, evalOp, Fe.Sonatina.H.caseEval, Fe.Sonatina.H.scalarWord,
                      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
                  · simp [stepTerm, evalOp, Fe.Sonatina.H.caseEval, Fe.Sonatina.H.scalarWord,
                      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
                split at hSomeOk; swap; · cases hSomeOk
                next vOpt1 vRes vOpt2 bidRet hSb hSt =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hSomeOk
                obtain ⟨⟨rfl, rfl⟩, hRetOk⟩ := hSomeOk
                cases hbR : f.block? bidRet with
                | none => rw [hbR] at hRetOk; cases hRetOk
                | some bRet =>
                  rw [hbR] at hRetOk; simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hRetOk
                  obtain ⟨⟨hbRp, hbRb⟩, hbRt⟩ := hRetOk
                  obtain ⟨boS, hbmS, hresS⟩ := hblocks_step_body hbS hbSp hblksS
                  rw [hSb] at hbmS
                  have hvOptE : evalOp ((env0.insert vOpt2 (.agg [.int tb 1, .agg [.int 8 (w.memory.get! (e.addr + (off + 32 + idx))).toNat]])).insert vTag' (.int tb 1)) (.var vOpt2) =
                      some (.agg [.int tb 1, .agg [.int 8 (w.memory.get! (e.addr + (off + 32 + idx))).toNat]]) := by
                    simp only [evalOp]; rw [insert_ne hneTag, Std.TreeMap.getElem?_insert_self]
                  obtain ⟨env3, hbv3, hbmS1⟩ := hbody_step_ok_ds hbmS (by
                    simp only [stepInst, hvOptE, Fe.Sonatina.H.Val.enumParts, beq_self_eq_true, ↓reduceIte]; rfl)
                  have he3 := bindVals_nil_eq hbv3; subst he3
                  obtain ⟨env4, hbv4, hbmS2⟩ := hbody_step_ok_ds hbmS1 (by
                    simp only [stepInst, hvOptE, Fe.Sonatina.H.Val.enumParts, beq_self_eq_true, ↓reduceIte]; rfl)
                  have he4 := bindVals_one_eq hbv4; subst he4
                  have hSeq := hbody_nil_eq hbmS2; subst hSeq
                  have hblksR := hblocks_jump_next_ds hSt hresS
                  obtain ⟨boR, hbmR, hresR⟩ := hblocks_step_body hbR hbRp hblksR
                  rw [hbRb] at hbmR; have hReq := hbody_nil_eq hbmR; subst hReq
                  exact hblocks_ret_vals_ds hbRt (by simp [evalOp]) hresR
              · intro hge
                obtain ⟨tb, hretEq⟩ := hget.2 hge
                subst hretEq
                obtain ⟨env1, hbv1, hbm1_1⟩ := hcontG
                have he1 := bindVals_one_eq hbv1; subst he1
                obtain ⟨env2, hbv2, hbm1_2⟩ := hbody_step_ok_ds hbm1_1 (by
                  simp [stepInst, evalOp, Fe.Sonatina.H.Val.enumParts]; exact ⟨rfl, rfl⟩)
                have he2 := bindVals_one_eq hbv2; subst he2
                have h1eq := hbody_nil_eq hbm1_2; subst h1eq
                rw [h1t] at hres1
                have hblksN : ExecBlocks S I f ((env0.insert vOpt' (.agg [.int tb 0, .agg []])).insert vTag' (.int tb 0)) (some bid1) bidNone st o := by
                  rcases hres1 with ⟨d, ht, hd⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
                  · simp [stepTerm, evalOp, Fe.Sonatina.H.caseEval, Fe.Sonatina.H.scalarWord,
                      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
                    subst ht; exact hd
                  · simp [stepTerm, evalOp, Fe.Sonatina.H.caseEval, Fe.Sonatina.H.scalarWord,
                      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
                  · simp [stepTerm, evalOp, Fe.Sonatina.H.caseEval, Fe.Sonatina.H.scalarWord,
                      Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word] at ht
                split at hNoneOk; swap; · cases hNoneOk
                next gOob hNb hNt =>
                obtain ⟨boN, hbmN, hresN⟩ := hblocks_step_body hbN hbNp hblksN
                rw [hNb] at hbmN
                obtain ⟨oOob, hco, hcontOob⟩ := hbody_call_out_ds hbmN rfl
                have hcoEq := uIndexOob_sound hNoneOk hco
                subst hcoEq; subst hcontOob
                exact hresN
      | _ => rw [ht0] at hrest; cases hrest
    | _ => rw [ht0] at hrest; cases hrest

private theorem reachesRetVar_sound {S : HSection} {I : ExecutionEnv} {f : HFunc}
    {vRes : Nat} {v : Fe.Sonatina.H.Val} {fuel bid : Nat} {prev : Option Nat} {env : HEnv}
    {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : reachesRetVar f vRes fuel bid = true) (hv : env[vRes]? = some v)
    (hblks : ExecBlocks S I f env prev bid st o) : o = .ret [v] st := by
  induction fuel generalizing prev bid with
  | zero => cases hok
  | succ fuel ih =>
    unfold reachesRetVar at hok
    cases hb : f.block? bid with
    | none => rw [hb] at hok; cases hok
    | some blk =>
      rw [hb] at hok; simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
      obtain ⟨⟨hbp, hbb⟩, ht⟩ := hok
      obtain ⟨bo, hbm, hres⟩ := hblocks_step_body hb hbp hblks
      rw [hbb] at hbm; have heq := hbody_nil_eq hbm; subst heq
      split at ht
      · next v' htm =>
        simp only [beq_iff_eq] at ht; subst ht
        exact hblocks_ret_vals_ds htm (by simp [evalOp, hv]) hres
      · next nxt htm =>
        exact ih ht (hblocks_jump_next_ds htm hres)
      · cases ht

private theorem uBytesByteAt_sound {S : HSection} {I : ExecutionEnv} {G : W} {s : InterpState} {w : World}
    {g : String} {e : HeapEntry} {off len enc idx : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : uBytesByteAtOk S.module g = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hlen : len < 2 ^ 256) (hidx : idx < 2 ^ 256) (hoff32 : off + 32 < 2 ^ 256)
    (hfit : idx < len → off + 32 + idx + 1 ≤ e.len ∧ off + 32 + idx < 2 ^ 256 ∧
      Written G e.block (off + 32 + idx))
    (hrun : ExecFunc S I g [.agg [.ptr e.block off, .int 256 len, .int 256 enc], .int 256 idx] st o) :
    (idx < len → ∃ st', o = .ret [.int 8 (w.memory.get! (e.addr + (off + 32 + idx))).toNat] st' ∧ StRel G s w st') ∧
    (len ≤ idx → o = .halt (.ends (.error (.revert (panicData 50))))) := by
  unfold uBytesByteAtOk at hok
  cases hf : S.module.func? g with
  | none => rw [hf] at hok; cases hok
  | some f =>
    rw [hf] at hok; dsimp only at hok
    generalize hp : f.params = ps at hok
    generalize hb0 : f.blocks.head? = mh at hok
    split at hok; swap; · cases hok
    rename_i p0 t0 p1 b0
    simp only [Bool.and_eq_true, bne_iff_ne, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨_, hne⟩, hb0p⟩, hb0s⟩ := hok
    split at hb0s; swap; · cases hb0s
    next vObj _ slName bid1 h0b h0t =>
    simp only [Bool.and_eq_true, bne_iff_ne] at hb0s
    obtain ⟨⟨⟨hslPair, hvObj0⟩, hvObj1⟩, hrest1⟩ := hb0s
    have hsl : S.module.structs.lookup slName = some [.int 256, .int 256] := by
      unfold isPairI256Struct at hslPair; exact beq_iff_eq.mp hslPair
    cases hb1 : f.block? bid1 with
    | none => rw [hb1] at hrest1; cases hrest1
    | some b1 =>
      rw [hb1] at hrest1; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest1
      obtain ⟨⟨hb1p, hb1b⟩, hrest1t⟩ := hrest1
      cases ht1 : b1.term with
      | base bt1 =>
        cases bt1 with
        | jump bid3 =>
          rw [ht1] at hrest1t; dsimp only at hrest1t
          cases hb3 : f.block? bid3 with
          | none => rw [hb3] at hrest1t; cases hrest1t
          | some b3 =>
            rw [hb3] at hrest1t; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest1t
            obtain ⟨hb3p, hb3s⟩ := hrest1t
            split at hb3s; swap; · cases hb3s
            next vPtr gPP p0a vLen p0b bid5 h3b h3t =>
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb3s
            obtain ⟨rfl, rfl, hppOk, hvPtr0, hvPtr1, hvPtrO, hvLen0, hvLen1, hvLenO, hvLenP, hrest5⟩ := hb3s
            cases hb5 : f.block? bid5 with
            | none => rw [hb5] at hrest5; cases hrest5
            | some b5 =>
              rw [hb5] at hrest5; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest5
              obtain ⟨hb5p, hb5s⟩ := hrest5
              split at hb5s; swap; · cases hb5s
              next vAgg _ slName1 vPtr' vLen' slName2 vObj1 vAgg' bid4 h5b h5t =>
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hb5s
              obtain ⟨rfl, rfl, rfl, rfl, hvAgg1, hvAggO, rfl, rfl, hrest4⟩ := hb5s
              cases hb4 : f.block? bid4 with
              | none => rw [hb4] at hrest4; cases hrest4
              | some b4 =>
                rw [hb4] at hrest4; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest4
                obtain ⟨⟨hb4p, hb4b⟩, hrest4t⟩ := hrest4
                cases ht4 : b4.term with
                | base bt4 =>
                  cases bt4 with
                  | jump bid2 =>
                    rw [ht4] at hrest4t; dsimp only at hrest4t
                    cases hb2 : f.block? bid2 with
                    | none => rw [hb2] at hrest4t; cases hrest4t
                    | some b2 =>
                      rw [hb2] at hrest4t; simp only [Bool.and_eq_true, List.isEmpty_iff] at hrest4t
                      obtain ⟨hb2p, hb2s⟩ := hrest4t
                      split at hb2s; swap; · cases hb2s
                      next vRes gSliceByteAt vObj2 p1b bidAfter h2b h2t =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hb2s
                      obtain ⟨⟨⟨rfl, rfl⟩, hsbaOk⟩, hreach⟩ := hb2s
                      obtain ⟨env0, hp0, hp1, hblks0⟩ := execFunc_enter_2 hf hp hne hb0 hrun
                      obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body (block?_of_head? hb0) hb0p hblks0
                      rw [h0b] at hbm0
                      have hslHT : Fe.Sonatina.H.Ty.hType S.module.structs Fe.Sonatina.H.sizeFuel (.struct slName2) = true := by
                        simp [Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, hsl, show (256 : Nat) ∈ Fe.Sonatina.H.widths by decide]
                      have hslSz : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel (.struct slName2) = some 64 := by
                        simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hsl]
                      cases hbm0 with
                      | step hst _ _ => simp [stepInst] at hst
                      | exit hst => simp [stepInst] at hst
                      | ub hst => simp [stepInst] at hst
                      | alloca ha _ _ _ _ _ => cases ha
                      | malloc ha _ _ _ _ _ _ _ => cases ha
                      | exhausted ha _ _ _ => cases ha
                      | call ha _ _ _ _ => cases ha
                      | callHalt ha _ _ => cases ha
                      | objAlloc ha hsz haddrO hfreshO hbv0 hbm0' =>
                        cases ha
                        rw [hslSz] at hsz; cases hsz
                        have he0 := bindVals_one_eq hbv0; subst he0
                        have h0eq := hbody_nil_eq hbm0'; subst h0eq
                        rename_i objAddr objFresh
                        let objBlk := st.blocks.size
                        let st1 := st.allocObj 64 objAddr objFresh
                        have hobj1 : ObjBlock st1 objBlk 64 := by
                          refine ⟨⟨64, (objFresh.map Fe.Sonatina.H.MByte.unw).toArray, objAddr, .obj⟩, ?_, rfl, rfl,
                            by simp [hfreshO], by decide⟩
                          simp [st1, objBlk, Fe.Sonatina.H.State.allocObj]
                        have hblks1 := hblocks_jump_next_ds h0t hres0
                        obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1 hb1p hblks1
                        rw [hb1b] at hbm1; have h1eq := hbody_nil_eq hbm1; subst h1eq
                        have hblks3 := hblocks_jump_next_ds ht1 hres1
                        obtain ⟨bo3, hbm3, hres3⟩ := hblocks_step_body hb3 hb3p hblks3
                        rw [h3b] at hbm3
                        obtain ⟨oPP, hcpp, hcontPP⟩ := hbody_call_out_ds hbm3 (by simp [evalOp, insert_ne hvObj0, hp0]; rfl)
                        have hcppEq := uPayloadPtr_sound hppOk hoff32 hcpp
                        subst hcppEq
                        obtain ⟨env1, hbv1, hbm3_1⟩ := hcontPP
                        have he1 := bindVals_one_eq hbv1; subst he1
                        obtain ⟨env2, hbv2, hbm3_2⟩ := hbody_step_ok_ds hbm3_1 (by
                          simp [stepInst, evalOp, insert_ne hvPtr0, insert_ne hvObj0, hp0]; exact ⟨rfl, rfl⟩)
                        have he2 := bindVals_one_eq hbv2; subst he2
                        have h3eq := hbody_nil_eq hbm3_2; subst h3eq
                        have hblks5 := hblocks_jump_next_ds h3t hres3
                        obtain ⟨bo5, hbm5, hres5⟩ := hblocks_step_body hb5 hb5p hblks5
                        rw [h5b] at hbm5
                        have hvPtrE : (((env0.insert vObj2 (.ptr st.blocks.size 0)).insert vPtr' (.ptr e.block (off + 32))).insert vLen' (.int 256 len))[vPtr']? =
                            some (.ptr e.block (off + 32)) := by
                          rw [insert_ne hvLenP, Std.TreeMap.getElem?_insert_self]
                        obtain ⟨env3, hbv3, hbm5_1⟩ := hbody_step_ok_ds hbm5 (by
                          simp only [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, hvPtrE,
                            Std.TreeMap.getElem?_insert_self, List.mapM_cons, List.mapM_nil,
                            Option.pure_def, Option.bind_eq_bind, Option.bind_some,
                            Fe.Sonatina.H.HSection.ctx, hslHT, Fe.Sonatina.H.Val.fitsIn,
                            Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.Ty.fieldTys, hsl,
                            beq_self_eq_true, Bool.true_and, hoff32, hlen]; rfl)
                        have he3 := bindVals_one_eq hbv3; subst he3
                        have hrangeObj : st1.range (.ptr st.blocks.size 0) 64 = some (.at st.blocks.size 0) := by
                          obtain ⟨ob, hob, _, hobsz, _, _⟩ := hobj1
                          simp [Fe.Sonatina.H.State.range, hob, hobsz, objBlk]
                        let st2 := st1.write (.at objBlk 0) (Fe.Sonatina.H.Val.agg [.ptr e.block (off + 32), .int 256 len]).cells
                        obtain ⟨env4, hbv4, hbm5_2⟩ := hbody_step_ok_ds hbm5_1 (by
                          show stepInst S.ctx I _ st1 _ = .ok [] st2
                          simp only [stepInst, evalOp, insert_ne hvAggO, insert_ne hvLenO, insert_ne hvPtrO,
                            Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.HSection.ctx, hslHT, hslSz,
                            Fe.Sonatina.Ty.fieldTys, hsl, Fe.Sonatina.H.Val.fitsEach,
                            Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.Val.isScalar, hoff32, hlen,
                            decide_true, Bool.and_true, beq_self_eq_true, ↓reduceIte, hrangeObj]; rfl)
                        have he4 := bindVals_nil_eq hbv4; subst he4
                        have h5eq := hbody_nil_eq hbm5_2; subst h5eq
                        have hblks4 := hblocks_jump_next_ds h5t hres5
                        obtain ⟨bo4, hbm4, hres4⟩ := hblocks_step_body hb4 hb4p hblks4
                        rw [hb4b] at hbm4; have h4eq := hbody_nil_eq hbm4; subst h4eq
                        have hblks2 := hblocks_jump_next_ds ht4 hres4
                        obtain ⟨bo2, hbm2, hres2⟩ := hblocks_step_body hb2 hb2p hblks2
                        rw [h2b] at hbm2
                        have hrelSt2 : StRel G s w st2 :=
                          StRel.keepBlocks hrel rfl rfl
                            (by simp [st2, st1, Fe.Sonatina.H.write_blocks_size, Fe.Sonatina.H.State.allocObj])
                            (fun k hk => by
                              show (st1.write (.at objBlk 0) _).blocks[k]? = st.blocks[k]?
                              rw [Fe.Sonatina.H.write_blocks_get?]
                              have hneK : k ≠ objBlk := Nat.ne_of_lt hk
                              simp [st1, Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hk, hneK])
                        obtain ⟨hobj2, hwrObj0, hwrObj1, hldObj0, hldObj1⟩ :=
                          tempSlice_store_loads (b := e.block) (o := off + 32) (len := len) hobj1 hoff32 hlen
                        have hvObjE : ((((env0.insert vObj2 (.ptr st.blocks.size 0)).insert vPtr' (.ptr e.block (off + 32))).insert vLen' (.int 256 len)).insert vAgg' (.agg [.ptr e.block (off + 32), .int 256 len]))[vObj2]? =
                            some (.ptr st.blocks.size 0) := by
                          rw [insert_ne hvAggO, insert_ne hvLenO, insert_ne hvPtrO, Std.TreeMap.getElem?_insert_self]
                        have hvP1E : ((((env0.insert vObj2 (.ptr st.blocks.size 0)).insert vPtr' (.ptr e.block (off + 32))).insert vLen' (.int 256 len)).insert vAgg' (.agg [.ptr e.block (off + 32), .int 256 len]))[p1b]? =
                            some (.int 256 idx) := by
                          rw [insert_ne hvAgg1, insert_ne hvLen1, insert_ne hvPtr1, insert_ne hvObj1, hp1]
                        obtain ⟨oS, hcs, hcontS⟩ := hbody_call_out_ds hbm2 (by
                          simp only [List.mapM_cons, List.mapM_nil, evalOp, hvObjE, hvP1E,
                            Option.pure_def, Option.bind_eq_bind, Option.bind_some]; rfl)
                        have hsba := uMemSliceByteAt_sound hsbaOk hsl hrelSt2 he hobj2 hwrObj0 hwrObj1 hldObj0 hldObj1 hlen hidx hfit hcs
                        constructor
                        · intro hlt
                          have hretEq := hsba.1 hlt
                          subst hretEq
                          obtain ⟨env5, hbv5, hbm2_1⟩ := hcontS
                          have he5 := bindVals_one_eq hbv5; subst he5
                          have h2eq := hbody_nil_eq hbm2_1; subst h2eq
                          have hblksA := hblocks_jump_next_ds h2t hres2
                          exact ⟨st2, reachesRetVar_sound hreach Std.TreeMap.getElem?_insert_self hblksA, hrelSt2⟩
                        · intro hge
                          have hhaltEq := hsba.2 hge
                          subst hhaltEq; subst hcontS
                          exact hres2
                  | _ => rw [ht4] at hrest4t; cases hrest4t
                | _ => rw [ht4] at hrest4t; cases hrest4t
        | _ => rw [ht1] at hrest1t; cases hrest1t
      | _ => rw [ht1] at hrest1t; cases hrest1t

/-! ## Section 5: N-side Simulation Lemmas -/

private theorem placeBase_capTarget_eq {pb : PlaceBase} {n : Nat}
    (h : (pb == PlaceBase.capabilityTarget n) = true) : pb = PlaceBase.capabilityTarget n := by
  cases pb with
  | capabilityTarget m =>
    have hm : m = n := beq_iff_eq.mp h
    rw [hm]
  | _ => cases h

private theorem placeBase_deref_eq {pb : PlaceBase} {n : Nat}
    (h : (pb == PlaceBase.deref n) = true) : pb = PlaceBase.deref n := by
  cases pb with
  | deref m =>
    have hm : m = n := beq_iff_eq.mp h
    rw [hm]
  | _ => cases h

private theorem step_load_capField {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {rest : List Frame} {s : InterpState} {w : World}
    {sid v car fidx : Nat} {pl : Fe.IR.Place} {md : ReadMode} {c : Nat} {path : List CellStep}
    {x : Value} {fs : Array Value} {fv : Value}
    (hat : AtStmt fr blk ⟨sid, .define v (.load pl md)⟩)
    (hplB : pl.base = .capabilityTarget car) (hplP : pl.path = #[.field fidx])
    (hcar : fr.env[car]? = some (some (.ref (.cell c path))))
    (hcap : hasCapFieldDS P fr.body car fidx = true)
    (hcell : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg fs))
    (hfv : fs[fidx]? = some fv) (hvlt : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v fv).succ :: rest⟩ s w := by
  unfold hasCapFieldDS at hcap
  cases hvi : fr.body.values[car]? with
  | none => rw [hvi] at hcap; cases hcap
  | some vi =>
    rw [hvi] at hcap; dsimp only at hcap
    cases hti : P.types[vi.ty]? with
    | none => rw [hti] at hcap; cases hcap
    | some ti =>
      rw [hti] at hcap; dsimp only at hcap
      cases htk : ti.kind with
      | capability acc sty =>
        rw [htk] at hcap; dsimp only at hcap
        cases hsi : P.types[sty]? with
        | none => rw [hsi] at hcap; cases hcap
        | some si =>
          rw [hsi] at hcap; dsimp only at hcap
          cases hsk : si.kind with
          | struct sfs =>
            rw [hsk] at hcap
            have hflt : fidx < sfs.size := by simpa using hcap
            have hplEq : pl = ⟨.capabilityTarget car, #[.field fidx], pl.ty⟩ := by
              cases pl; dsimp only at hplB hplP; subst hplB; subst hplP; rfl
            have hvt : (fr.valueTy car : InterpM Fe.EVM.Env World TypeId) = pure vi.ty := by
              simp [Frame.valueTy, hvi, expectSome_some]
            have hfs : Fe.Sem.fieldTys si = some (sfs.map (·.ty)) := by simp [Fe.Sem.fieldTys, hsk]
            have hft : (sfs.map (·.ty))[fidx]? = some (sfs[fidx]).ty := by
              simp [Array.getElem?_eq_getElem hflt]
            have hstep1 : StepTo P host I ⟨fr :: rest⟩ s w
                ⟨{ fr with work := [.walk (.cell c path) sty [.field fidx] (.load v pl.ty)] } :: rest⟩ s w := by
              unfold StepTo; rw [step_atStmt P host hat, hplEq]
              simp only [execStatement, statementWork, placeBase, Frame.value, hcar, hvt, expectSome_some, pure_bind,
                selectAccess, typeInfo, hti, htk, pinRef]
              rfl
            have hgetApp : x.get (path ++ [CellStep.field fidx]) = .ok fv := by
              rw [Fe.Sem.Value.get_append, hget]; dsimp only [bind, Except.bind]; simp [Value.get, hfv]
            have hstTy : (stepTy P sty (.field fidx) : InterpM Fe.EVM.Env World TypeId) = pure (sfs[fidx]).ty :=
              stepTy_field hsi (by rw [hfs]; simp [hft])
            have hstep2 : StepTo P host I
                ⟨{ fr with work := [.walk (.cell c path) sty [.field fidx] (.load v pl.ty)] } :: rest⟩ s w
                ⟨{ fr with work := [.define v fv] } :: rest⟩ s w := by
              unfold StepTo
              simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, refStep,
                hstTy, typeInfo, hsi, pinRef, afterPlace, loadRef,
                StateT.run_map, StateT.run_bind, readCell_run hcell hgetApp, pure_bind]
              rfl
            have hstep3 : StepTo P host I ⟨{ fr with work := [.define v fv] } :: rest⟩ s w
                ⟨(fr.setVal v fv).succ :: rest⟩ s w :=
              stepTo_define P host I hat.flags hat.block hat.stmt rfl hvlt
            exact .step hstep1 (.step hstep2 (.single hstep3))
          | _ => rw [hsk] at hcap; cases hcap
      | _ => rw [htk] at hcap; cases hcap

private theorem step_load_deref_u8 {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {rest : List Frame} {s : InterpState} {w : World}
    {sid v ptrV addr : Nat} {pl : Fe.IR.Place} {md : ReadMode} {vi : ValueInfo} {ti : TypeInfo} {pty : TypeId}
    {pi : TypeInfo}
    (hat : AtStmt fr blk ⟨sid, .define v (.load pl md)⟩)
    (hplB : pl.base = .deref ptrV) (hplP : pl.path = #[]) (hplT : pl.ty = pty)
    (hptr : fr.env[ptrV]? = some (some (.ptr addr)))
    (hvi : fr.body.values[ptrV]? = some vi) (hti : P.types[vi.ty]? = some ti)
    (htk : ti.kind = .ptr pty .memory)
    (hpi : P.types[pty]? = some pi) (hpk : pi.kind = .int 8 false)
    (hpmem : pi.memory.map (·.size) = some 1)
    (hmem_fit : addr + 1 ≤ w.memory.size) (hvlt : v < fr.env.size) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal v (.int (w.memory.get! addr).toNat)).succ :: rest⟩ s w := by
  cases hml : pi.memory with
  | none => rw [hml] at hpmem; cases hpmem
  | some ml =>
    rw [hml] at hpmem; simp only [Option.map_some, Option.some.injEq] at hpmem
    have hplEq : pl = ⟨.deref ptrV, #[], pty⟩ := by
      cases pl; dsimp only at hplB hplP hplT; subst hplB; subst hplP; subst hplT; rfl
    have hmemRead : ((specHost regionLen creations).memRead addr 1).exec I w =
        some (.ok (w.memory.readWithPadding addr 1, w)) := rfl
    have hstep1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
        ⟨{ fr with work := [.walk (.host .memory addr none) pty [] (.load v pty)] } :: rest⟩ s w := by
      unfold StepTo; rw [step_atStmt P _ hat, hplEq]
      simp only [execStatement, statementWork, placeBase, Frame.value, hptr, Frame.valueTy, hvi,
        typeInfo, hti, htk, expectSome_some, pure_bind,
        StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
        StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
        StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map]
    have hbn : Fe.Sem.bytesNat (w.memory.readWithPadding addr 1) = (w.memory.get! addr).toNat :=
      bytesNat_read1 w.memory addr hmem_fit
    have hbyteLt : (w.memory.get! addr).toNat < 256 := UInt8.toNat_lt _
    have hstep2 : StepTo P (specHost regionLen creations) I
        ⟨{ fr with work := [.walk (.host .memory addr none) pty [] (.load v pty)] } :: rest⟩ s w
        ⟨{ fr with work := [.define v (.int (w.memory.get! addr).toNat)] } :: rest⟩ s w := by
      unfold StepTo
      simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, loadRef]
      unfold loadBytes
      simp only [typeInfo, hpi, hpk, memLayout, hml, hpmem, bytesRead, expectSome_some,
        Fe.Sem.IntTy.ofPattern, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind,
        List.append_nil,
        StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
        StateT.run_map, ExceptT.run_map, Fe.M.exec_map,
        StateT.run_pure, ExceptT.run_pure, Except.map]
      simp only [liftHost, StateT.run, ExceptT.run, ExceptT.mk, Fe.M.exec_map, hmemRead,
        Fe.M.exec_pure, hbn, Nat.mod_eq_of_lt hbyteLt]
    have hstep3 : StepTo P (specHost regionLen creations) I
        ⟨{ fr with work := [.define v (.int (w.memory.get! addr).toNat)] } :: rest⟩ s w
        ⟨(fr.setVal v (.int (w.memory.get! addr).toNat)).succ :: rest⟩ s w :=
      stepTo_define P (specHost regionLen creations) I hat.flags hat.block hat.stmt rfl hvlt
    exact .step hstep1 (.step hstep2 (.single hstep3))

private theorem step_define_enumMake_0 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {rest : List Frame} {s : InterpState} {w : World}
    {sid v tag : Nat} {ty : TypeId}
    (hat : AtStmt fr blk ⟨sid, .define v (.enumMake ty tag #[])⟩) (hvlt : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.variant tag #[])).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, evalExpr, Array.mapM_empty, pure_bind, map_pure,
    define_eq hvlt, next_eq (fr := fr.setVal v (.variant tag #[])) hat.flags hat.block hat.stmt]
  rfl

private theorem step_define_enumMake_1 {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {rest : List Frame} {s : InterpState} {w : World}
    {sid v tag : Nat} {ty : TypeId} {op0 : Operand} {x0 : Value}
    (hat : AtStmt fr blk ⟨sid, .define v (.enumMake ty tag #[op0])⟩)
    (hx0 : fr.env[op0.value]? = some (some x0)) (hvlt : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.variant tag #[x0])).succ :: rest⟩ s w := by
  unfold StepTo; rw [step_atStmt P host hat]
  simp only [execStatement, statementWork, evalExpr, Array.mapM_eq_mapM_toList, List.mapM_cons,
    List.mapM_nil, Frame.value, hx0, pure_bind, map_pure,
    define_eq hvlt, next_eq (fr := fr.setVal v (.variant tag #[x0])) hat.flags hat.block hat.stmt]
  rfl

private theorem nPayloadPtr_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {ppN : FuncId} {c : Nat} {path : List CellStep} {x : Value} {addr len enc : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : nPayloadPtrOk P ppN = true)
    (hc : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg #[.ptr addr, .int len, .int enc]))
    (haddr : addr < 2 ^ 256) (hsum : addr + 32 < 2 ^ 256) :
    ReturnsTo P (specHost regionLen creations) I ppN #[.ref (.cell c path)] #[] rest s w
      (.ptr (addr + 32)) s w := by
  unfold nPayloadPtrOk at hok
  cases hb : bodyOf P ppN with
  | none => rw [hb] at hok; cases hok
  | some b =>
    rw [hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblk0⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblk0; cases hblk0
    | some blk0 =>
      rw [h0] at hblk0; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
      obtain ⟨_, hst⟩ := hblk0
      split at hst; swap; · cases hst
      next sid0 vPtr pl0 md0 sid1 v32 c32 sid2 vOut sp2 offN argsOff effsOff ro hs0 ht0 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hst
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvPtrLt, hv32Lt⟩, hvOutLt⟩, hvPtr0⟩, hv320⟩, hv32Ptr⟩, hcap0⟩, hplB⟩, hplP⟩, hc32⟩, hoffOk⟩, haOff⟩, hro⟩ := hst
      have hnf := simpleBody_noFlags hsb
      have hent0 := simpleBody_entry hsb
      have hvalLe := simpleBody_valLe hsb
      have hplPEq := projFieldIs_eq hplP
      have hent := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
        (v0 := .ref (.cell c path)) (s := s) (w := w) hb hsb
        (fun i hi _ => by cases i with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
      let fr0 := (frame0 ppN b #[] s.cells.size).setVal 0 (.ref (.cell c path))
      have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
      have hSt : ∀ (k : Nat) st_k, (([⟨sid0, .define vPtr (.load pl0 md0)⟩,
          ⟨sid1, .define v32 (.const c32)⟩,
          ⟨sid2, .define vOut (.call sp2 offN argsOff effsOff)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
          blk0.statements[k]? = some st_k := by
        intro k st_k hk; rw [← Array.getElem?_toList, hs0]; exact hk
      have hst0 := step_load_capField (host := specHost regionLen creations) (I := I) (fr := fr0) (blk := blk0)
        (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr0, frame0, hent0, h0], hSt 0 _ rfl, rfl⟩
        (placeBase_capTarget_eq hplB) hplPEq (by exact setVal_env_self (by simp [frame0]; exact Nat.lt_of_lt_of_le (by decide) hvalLe))
        hcap0 hc hget rfl (by rw [h0sz]; exact hvPtrLt)
      let fr1 := (fr0.setVal vPtr (.ptr addr)).succ
      have hst1 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr1) (blk := blk0) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr1, fr0, frame0, hent0, h0], hSt 1 _ rfl, rfl⟩
        (evalExpr_sconstInt (by decide) hc32) (by simp [fr1, h0sz, hv32Lt])
      let fr2 := (fr1.setVal v32 (.int 32)).succ
      obtain ⟨heOff, hmaOff⟩ := mapM_args_2_ds (fr := fr2) haOff
        (by rw [show fr2.env[vPtr]? = fr1.env[vPtr]? from succ_setVal_env_ne hv32Ptr.symm]; exact succ_setVal_env_self (by rw [h0sz]; exact hvPtrLt))
        (by exact succ_setVal_env_self (by simp [fr1, h0sz, hv32Lt]))
      subst heOff
      have hst2 := step_call_ptrOffsetBytes_ds (regionLen := regionLen) (creations := creations) (I := I)
        (fr := fr2) (blk := blk0) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, h0], hSt 2 _ rfl, rfl⟩
        hmaOff hoffOk haddr (by decide) (by simp [fr2, fr1, h0sz, hvOutLt])
      rw [Nat.mod_eq_of_lt hsum] at hst2
      let fr3 := (fr2.setVal vOut (.ptr (addr + 32))).succ
      have hret : AtReturn fr3 (.ptr (addr + 32)) :=
        atReturn_some_ds hnf (by simp [fr3, fr2, fr1, fr0, frame0, hent0, h0])
          (by rw [← Array.getElem?_toList, hs0]; rfl) ht0 rfl
          (by simp [fr3, fr2, fr1, fr0, frame0]) (by simp [fr3, fr2, fr1, fr0, frame0])
          (by rw [hro]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hvOutLt]))
      exact ⟨fr0, s, w, fr3, hent, hst0.trans ((Steps.single hst1).trans hst2), hret⟩

private theorem nBytesSpanRef_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {spanN : FuncId} {caller : Frame} {resV c : Nat} {path : List CellStep}
    {x : Value} {addr len enc : Nat} {s : InterpState} {w : World} {rest : List Frame}
    (hok : nBytesSpanRefOk P spanN = true)
    (haddr : addr < 2 ^ 256) (hsum : addr + 32 < 2 ^ 256)
    (hc : s.cells[c]? = some (some x)) (hget : x.get path = .ok (.agg #[.ptr addr, .int len, .int enc]))
    (hpend : caller.pending = some ⟨.define resV, #[]⟩) (hnoSess : caller.sessions = #[])
    (hresV : resV < caller.env.size) (hflC : NoFlags caller.body)
    (hblkC : ∃ blk st, caller.body.blocks[caller.block]? = some blk ∧ blk.statements[caller.stmt]? = some st) :
    ∃ (rt : RootInfo) (suspSpan : Frame),
      (∃ fr0, EnterOk P (specHost regionLen creations) I spanN #[.ref (.cell c path)] #[] s w fr0 s w ∧
        Steps P (specHost regionLen creations) I ⟨fr0 :: caller :: rest⟩ s w
          ⟨({ caller with pending := none, sessions := caller.sessions.push (resV, suspSpan, #[]) }.setVal resV (.ref (.cell s.cells.size []))).succ :: rest⟩
          { s with cells := s.cells.push (some (.agg #[.ptr (addr + 32), .int len])), tys := s.tys.push rt.ty } w) ∧
      (∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
        cEnd.pending = some ⟨.slide, #[]⟩ → NoFlags cEnd.body →
        (∃ blk st, cEnd.body.blocks[cEnd.block]? = some blk ∧ blk.statements[cEnd.stmt]? = some st) →
        Steps P (specHost regionLen creations) I ⟨suspSpan :: cEnd :: restE⟩ sE wE
          ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) := by
  unfold nBytesSpanRefOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hproj, hok⟩ := hok
  cases hb : bodyOf P spanN with
  | none => rw [hb] at hok; cases hok
  | some b =>
    rw [hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblks⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblks; cases hblks
    | some nb0 =>
      cases h1 : b.blocks[1]? with
      | none => rw [h0, h1] at hblks; cases hblks
      | some nb1 =>
        rw [h0, h1] at hblks; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
        obtain ⟨⟨_, hp1⟩, hst⟩ := hblks
        split at hst; swap; · cases hst
        next sid0 vPtr sp0 ppN argsPP effsPP sid1 vLen pl1 md1 sid2 vSl sp2 frpN argsFrp effsFrp
            yv resT sidE acc hs0 ht0 hs1 ht1 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff] at hst
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvPtrLt, hvLenLt⟩, hvSlLt⟩, hvPtr0⟩, hvLen0⟩, hvLenPtr⟩, hvSl0⟩,
            hcap1⟩, hppOk⟩, haPP⟩, hplB⟩, hplP⟩, hfrpOk⟩, haFrp⟩, hyv⟩, hresB⟩, hresA⟩, hacc⟩ := hst
        have hnf := simpleBody_noFlags hsb
        have hent0 := simpleBody_entry hsb
        have hvalLe := simpleBody_valLe hsb
        have hplPEq := projFieldIs_eq hplP
        have hent := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
          (v0 := .ref (.cell c path)) (s := s) (w := w) hb hsb
          (fun i hi _ => by cases i with | zero => exact ⟨_, rfl⟩ | succ _ => omega)
        let fr0 := (frame0 spanN b #[] s.cells.size).setVal 0 (.ref (.cell c path))
        have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
        have hSt0 : ∀ (k : Nat) st_k, (([⟨sid0, .define vPtr (.call sp0 ppN argsPP effsPP)⟩,
            ⟨sid1, .define vLen (.load pl1 md1)⟩,
            ⟨sid2, .define vSl (.call sp2 frpN argsFrp effsFrp)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
            nb0.statements[k]? = some st_k := by
          intro k st_k hk; rw [← Array.getElem?_toList, hs0]; exact hk
        obtain ⟨hePP, hmaPP⟩ := mapM_args_1_ds (fr := fr0) haPP
          (by exact setVal_env_self (by simp [frame0]; exact Nat.lt_of_lt_of_le (by decide) hvalLe))
        subst hePP
        have hppBody : (nBodyOf P ppN).isSome = true := by
          unfold nPayloadPtrOk at hppOk
          cases hbp : bodyOf P ppN with | none => rw [hbp] at hppOk; cases hppOk | some _ => exact bodyOf_nBodyOf_isSome hbp
        have hst0 := steps_call_body_define (host := specHost regionLen creations) (I := I)
          (rest := caller :: rest) (w := w)
          ⟨hnf, by simp [fr0, frame0, hent0, h0], hSt0 0 _ rfl, rfl⟩
          hmaPP hppBody (by rw [h0sz]; exact hvPtrLt) (by simp [fr0, frame0])
          (nPayloadPtr_sound (regionLen := regionLen) (creations := creations) (I := I)
            (rest := { fr0 with work := [], pending := some ⟨.define vPtr, #[]⟩ } :: caller :: rest)
            (w := w) hppOk hc hget haddr hsum)
        let fr1 := (fr0.setVal vPtr (.ptr (addr + 32))).succ
        have hst1 := step_load_capField (host := specHost regionLen creations) (I := I) (fr := fr1) (blk := nb0)
          (rest := caller :: rest) (s := s) (w := w)
          ⟨hnf, by simp [fr1, fr0, frame0, hent0, h0], hSt0 1 _ rfl, rfl⟩
          (placeBase_capTarget_eq hplB) hplPEq
          (by rw [show fr1.env[0]? = fr0.env[0]? from succ_setVal_env_ne hvPtr0.symm]; exact setVal_env_self (by simp [frame0]; exact Nat.lt_of_lt_of_le (by decide) hvalLe))
          hcap1 hc hget rfl (by simp [fr1, h0sz, hvLenLt])
        let fr2 := (fr1.setVal vLen (.int len)).succ
        obtain ⟨heFrp, hmaFrp⟩ := mapM_args_2_ds (fr := fr2) haFrp
          (by rw [show fr2.env[vPtr]? = fr1.env[vPtr]? from succ_setVal_env_ne hvLenPtr.symm]; exact succ_setVal_env_self (by rw [h0sz]; exact hvPtrLt))
          (by exact succ_setVal_env_self (by simp [fr1, h0sz, hvLenLt]))
        subst heFrp
        have hfrpBody : (nBodyOf P frpN).isSome = true := by
          unfold memSliceFromRawPartsRefOk Fe.Link2.fromRawPartsNOk at hfrpOk
          cases hbn : nBodyOf P frpN with | none => simp [hbn] at hfrpOk | some _ => simp
        obtain ⟨rt, suspFrp, _, ⟨frFrp0, hentFrp, hstepsFrp⟩, hslideFrp⟩ :=
          Fe.Link2.fromRawPartsN_sound_quiet (P := P) (regionLen := regionLen) (creations := creations) (I := I)
            (caller := { fr2 with work := [], pending := some ⟨.define vSl, #[]⟩ }) (resV := vSl)
            (addr := addr + 32) (len := len) (s := s) (w := w) (rest := caller :: rest)
            hfrpOk rfl (by simp [fr2, fr1, fr0, frame0]) (by simp [fr2, fr1, h0sz, hvSlLt]) hnf
            ⟨nb0, _, by simp [fr2, fr1, fr0, frame0, hent0, h0], hSt0 2 _ rfl⟩
        have hst2 := steps_call_proj_yield (host := specHost regionLen creations) (I := I)
          ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, h0], hSt0 2 _ rfl, rfl⟩
          hmaFrp hfrpBody hentFrp hstepsFrp
        let fr3 : Frame := ({ fr2 with pending := none, sessions := #[(vSl, suspFrp, #[])] }.setVal vSl (.ref (.cell s.cells.size []))).succ
        have hfr3Eq : ({ { fr2 with work := [], pending := some ⟨.define vSl, #[]⟩ } with
            pending := none, sessions := ({ fr2 with work := [], pending := some ⟨.define vSl, #[]⟩ }).sessions.push (vSl, suspFrp, #[]) }.setVal vSl (.ref (.cell s.cells.size []))).succ = fr3 := rfl
        rw [hfr3Eq] at hst2
        have hresTEq : resT = ⟨1, #[]⟩ := by cases resT; simp only [Successor.mk.injEq]; exact ⟨hresB, hresA⟩
        have hyield := yield_step_local (P := P) (host := specHost regionLen creations) (I := I)
          (fr := fr3) (caller := caller) (blk := nb0) (nb1 := nb1) (yv := yv)
          (val := .ref (.cell s.cells.size [])) (resV := resV) (rest := rest)
          (s := { s with cells := s.cells.push (some (.agg #[.ptr (addr + 32), .int len])), tys := s.tys.push rt.ty }) (w := w)
          hnf hflC (by simp [fr3, fr2, fr1, fr0, frame0, hent0, h0])
          (by rw [← Array.getElem?_toList, hs0]; rfl) rfl (by rw [ht0, hresTEq])
          (by rw [hyv]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hvSlLt]))
          h1 hp1 hpend (by simp [hnoSess]) hresV hblkC
        refine ⟨rt, { fr3 with block := 1, stmt := 0, work := [] },
          ⟨fr0, hent, hst0.trans (hst1.trans (hst2.trans (.single hyield)))⟩, ?_⟩
        intro cEnd sE wE restE hpEnd hflE hblkE
        let suspSpan : Frame := { fr3 with block := 1, stmt := 0, work := [] }
        have hSt1_0 : nb1.statements[0]? = some ⟨sidE, .«end» vSl⟩ := by
          rw [← Array.getElem?_toList, hs1]; simp [hacc]
        have hatEnd : AtStmt suspSpan nb1 ⟨sidE, .«end» vSl⟩ :=
          ⟨hnf, by simp [suspSpan, fr3, fr2, fr1, fr0, frame0, h1], hSt1_0, rfl⟩
        have hstEnd := steps_end_session (P := P) (host := specHost regionLen creations) (I := I)
          (rest := cEnd :: restE) (s := sE) (w := wE)
          hatEnd (by simp [suspSpan, fr3])
          (hslideFrp { suspSpan with sessions := #[], pending := some ⟨.slide, #[]⟩ }
            sE wE (cEnd :: restE) rfl hnf ⟨nb1, _, by simp [suspSpan, fr3, fr2, fr1, fr0, frame0, h1], hSt1_0⟩)
        let suspDone : Frame := { suspSpan with sessions := #[], pending := none, work := [] }.succ
        have hretNone : Steps P (specHost regionLen creations) I ⟨suspDone :: cEnd :: restE⟩ sE wE
            ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE := by
          have hblkD : suspDone.body.blocks[suspDone.block]? = some nb1 := by simp [suspDone, suspSpan, fr3, fr2, fr1, fr0, frame0, h1]
          have hstD : nb1.statements[suspDone.stmt]? = none := by
            simp only [suspDone, suspSpan, Frame.succ, Nat.zero_add]; rw [← Array.getElem?_toList, hs1]; rfl
          have hborD : suspDone.borrows = #[] := by simp [suspDone, suspSpan, fr3, fr2, fr1, fr0, frame0]
          obtain ⟨blkE, stE, hblkE', hstE'⟩ := hblkE
          have hflB := applyFlags_eq (ρ := Fe.EVM.Env) (σ := World) (fr := suspDone) hnf (.beforeTerminator suspDone.block)
          have hs1' : StepTo P (specHost regionLen creations) I ⟨suspDone :: cEnd :: restE⟩ sE wE
              ⟨{ cEnd with pending := none, work := [.storeBacks [], .finish] } :: restE⟩ sE wE := by
            unfold StepTo
            simp only [Sem.step, hblkD, hstD, show suspDone.work = [] from rfl, expectSome_some, pure_bind,
              hflB, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
              execTerminator, ht1, show suspDone.sessions = #[] from rfl, hborD,
              Array.isEmpty_empty, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hpEnd]
          have hs2' : StepTo P (specHost regionLen creations) I
              ⟨{ cEnd with pending := none, work := [.storeBacks [], .finish] } :: restE⟩ sE wE
              ⟨{ cEnd with pending := none, work := [.finish] } :: restE⟩ sE wE := by
            unfold StepTo
            simp only [Sem.step, hblkE', expectSome_some, pure_bind, stepWork,
              StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
            rfl
          have hs3' : StepTo P (specHost regionLen creations) I
              ⟨{ cEnd with pending := none, work := [.finish] } :: restE⟩ sE wE
              ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE := by
            unfold StepTo
            have hnxtE := next_eq (ρ := Fe.EVM.Env) (σ := World) (fr := { cEnd with pending := none, work := [.finish] }) hflE hblkE' hstE'
            simp only [Sem.step, hblkE', expectSome_some, pure_bind, stepWork, hnxtE,
              StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
            rfl
          exact .step hs1' (.step hs2' (.single hs3'))
        exact hstEnd.trans hretNone

private theorem nWrappingMul_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {mulN : FuncId} {idx : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hok : nWrappingMulOk P mulN = true) (hidx : idx < 2 ^ 256) :
    ReturnsTo P (specHost regionLen creations) I mulN #[.int idx, .int 1] #[] rest s w
      (.int idx) s w := by
  unfold nWrappingMulOk at hok
  cases hb : bodyOf P mulN with
  | none => rw [hb] at hok; cases hok
  | some b =>
    rw [hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblk0⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblk0; cases hblk0
    | some blk0 =>
      rw [h0] at hblk0; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
      obtain ⟨_, hst⟩ := hblk0
      split at hst; swap; · cases hst
      next sid0 vOut sp0 iMul argsM effsM ro hs0 ht0 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
      obtain ⟨⟨⟨hvOutLt, hro⟩, haM⟩, hiMul⟩ := hst
      cases hfn : P.funcs[iMul]? with
      | none => rw [hfn] at hiMul; cases hiMul
      | some fn =>
        rw [hfn] at hiMul; dsimp only at hiMul
        cases hfk : fn.kind with
        | body _ _ _ _ _ => rw [hfk] at hiMul; cases hiMul
        | intrinsic ik ps res tyArgs =>
          rw [hfk] at hiMul
          cases ik with
          | numeric nop =>
            cases nop with
            | binary bop =>
              cases bop with
              | mul ov =>
                cases ov with
                | checked => simp at hiMul
                | wrapping =>
                  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hiMul
                  obtain ⟨⟨⟨⟨⟨hpsz, ⟨tp0, htp0⟩⟩, ⟨tp1, htp1⟩⟩, hint0⟩, hint1⟩, hresInt⟩ := hiMul
                  have hpsEq : ps = #[ps[0]!, ps[1]!] := by
                    cases ps with
                    | mk l =>
                      cases l with | nil => simp at hpsz | cons x xs =>
                      cases xs with | nil => simp at hpsz | cons y ys =>
                      cases ys with | cons _ _ => simp at hpsz | nil => rfl
                  have hnf := simpleBody_noFlags hsb
                  have hent0 := simpleBody_entry hsb
                  have hvalLe := simpleBody_valLe hsb
                  have hent := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
                    (v0 := .int idx) (v1 := .int 1) (s := s) (w := w) hb hsb (fun _ _ h => by simp at h)
                  let fr0 := ((frame0 mulN b #[] s.cells.size).setVal 0 (.int idx)).setVal 1 (.int 1)
                  have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
                  have hSt0 : blk0.statements[0]? = some ⟨sid0, .define vOut (.call sp0 iMul argsM effsM)⟩ := by
                    rw [← Array.getElem?_toList, hs0]; rfl
                  obtain ⟨heM, hmaM⟩ := mapM_args_2_ds (fr := fr0) haM
                    (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                    (by simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
                  subst heM
                  have hsc := scalarArgs_pair_nonref (P := P) (host := specHost regionLen creations)
                    (keepViews := false) (p0 := ps[0]!) (p1 := ps[1]!)
                    (v0 := .int idx) (v1 := .int 1) (by simp [htp0]) (by simp [htp1])
                    (fun _ h => by cases h) (fun _ h => by cases h)
                  have hbv := binaryValue_u256_mulWrap (P := P) (a := idx) (b := 1) hint0
                  rw [Nat.mul_one, Nat.mod_eq_of_lt hidx] at hbv
                  have hst0 : StepTo P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w
                      ⟨(fr0.setVal vOut (.int idx)).succ :: rest⟩ s w := by
                    unfold StepTo
                    rw [step_atStmt P _ ⟨hnf, by simp [fr0, frame0, hent0, h0], hSt0, rfl⟩]
                    simp only [execStatement, statementWork, hfn, expectSome_some, pure_bind, hfk, hmaM]
                    have hintr : (intrinsic P (specHost regionLen creations) (.numeric (.binary (.mul .wrapping))) ps res tyArgs
                        #[.int idx, .int 1] : InterpM Env World Value) = pure (.int idx) := by
                      have hor : (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!][0]? <|> some res) =
                          some (unwrapViewTy P ps[0]!) := rfl
                      unfold intrinsic
                      rw [hpsEq]
                      simp only [show (#[ps[0]!, ps[1]!].size != (#[Value.int idx, Value.int 1] : Array Value).size) = false from rfl,
                        Bool.false_eq_true, ↓reduceIte, hsc, pure_bind, hor, expectSome_some]
                      exact hbv
                    rw [hintr]
                    simp only [pure_bind, define_eq (by rw [h0sz]; exact hvOutLt),
                      next_eq (fr := fr0.setVal vOut (.int idx)) hnf (by simp [fr0, frame0, hent0, h0]) hSt0]
                    rfl
                  let fr1 := (fr0.setVal vOut (.int idx)).succ
                  have hret : AtReturn fr1 (.int idx) :=
                    atReturn_some_ds hnf (by simp [fr1, fr0, frame0, hent0, h0])
                      (by rw [← Array.getElem?_toList, hs0]; rfl) ht0 rfl
                      (by simp [fr1, fr0, frame0]) (by simp [fr1, fr0, frame0])
                      (by rw [hro]; exact succ_setVal_env_self (by rw [h0sz]; exact hvOutLt))
                  exact ⟨fr0, s, w, fr1, hent, .single hst0, hret⟩
              | _ => simp at hiMul
            | _ => simp at hiMul
          | _ => simp at hiMul

private theorem nElem_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {elemN : FuncId} {base idx : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hok : nElemOk P elemN = true) (hbase : base < 2 ^ 256) (hidx : idx < 2 ^ 256) (hsum : base + idx < 2 ^ 256) :
    ReturnsTo P (specHost regionLen creations) I elemN #[.ptr base, .int idx] #[] rest s w
      (.ptr (base + idx)) s w := by
  unfold nElemOk at hok
  cases hb : bodyOf P elemN with
  | none => rw [hb] at hok; cases hok
  | some b =>
    rw [hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblk0⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblk0; cases hblk0
    | some blk0 =>
      rw [h0] at hblk0; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
      obtain ⟨_, hst⟩ := hblk0
      split at hst; swap; · cases hst
      next sid0 v1 c1 sid1 vIdx fIdx sid2 vMul sp2 mulN argsM effsM sid3 vOut sp3 offN argsO effsO ro hs0 ht0 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hst
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1Lt, hvIdxLt⟩, hvMulLt⟩, hvOutLt⟩, hv10⟩, hv11⟩, hvIdx0⟩, hvIdx1⟩, hvMul0⟩,
          hc1⟩, hfIdx⟩, hmulOk⟩, haM⟩, hoffOk⟩, haO⟩, hro⟩ := hst
      have hnf := simpleBody_noFlags hsb
      have hent0 := simpleBody_entry hsb
      have hvalLe := simpleBody_valLe hsb
      have hent := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
        (v0 := .ptr base) (v1 := .int idx) (s := s) (w := w) hb hsb (fun _ _ h => by simp at h)
      let fr0 := ((frame0 elemN b #[] s.cells.size).setVal 0 (.ptr base)).setVal 1 (.int idx)
      have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
      have hSt : ∀ (k : Nat) st_k, (([⟨sid0, .define v1 (.const c1)⟩,
          ⟨sid1, .define vIdx (.forward fIdx)⟩,
          ⟨sid2, .define vMul (.call sp2 mulN argsM effsM)⟩,
          ⟨sid3, .define vOut (.call sp3 offN argsO effsO)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
          blk0.statements[k]? = some st_k := by
        intro k st_k hk; rw [← Array.getElem?_toList, hs0]; exact hk
      have hst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0) (blk := blk0) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr0, frame0, hent0, h0], hSt 0 _ rfl, rfl⟩
        (evalExpr_sconstInt (by decide) hc1) (by rw [h0sz]; exact hv1Lt)
      let fr1 := (fr0.setVal v1 (.int 1)).succ
      have hst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr1) (blk := blk0) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr1, fr0, frame0, hent0, h0], hSt 1 _ rfl, rfl⟩
        (by rw [hfIdx]; rw [show fr1.env[1]? = fr0.env[1]? from succ_setVal_env_ne hv11.symm]; simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
        (by simp [fr1, h0sz, hvIdxLt])
      let fr2 := (fr1.setVal vIdx (.int idx)).succ
      obtain ⟨heM, hmaM⟩ := mapM_args_2_ds (fr := fr2) haM
        (by exact succ_setVal_env_self (by simp [fr1, h0sz, hvIdxLt]))
        (by rw [show fr2.env[v1]? = fr1.env[v1]? from succ_setVal_env_ne hvIdx1.symm]; exact succ_setVal_env_self (by rw [h0sz]; exact hv1Lt))
      subst heM
      have hmulBody : (nBodyOf P mulN).isSome = true := by
        unfold nWrappingMulOk at hmulOk
        cases hbm : bodyOf P mulN with | none => rw [hbm] at hmulOk; cases hmulOk | some _ => exact bodyOf_nBodyOf_isSome hbm
      have hst2 := steps_call_body_define (host := specHost regionLen creations) (I := I)
        (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, h0], hSt 2 _ rfl, rfl⟩
        hmaM hmulBody (by simp [fr2, fr1, h0sz, hvMulLt]) (by simp [fr2, fr1, fr0, frame0])
        (nWrappingMul_sound (regionLen := regionLen) (creations := creations) (I := I)
          (rest := { fr2 with work := [], pending := some ⟨.define vMul, #[]⟩ } :: rest)
          (s := s) (w := w) hmulOk hidx)
      let fr3 := (fr2.setVal vMul (.int idx)).succ
      obtain ⟨heO, hmaO⟩ := mapM_args_2_ds (fr := fr3) haO
        (by rw [show fr3.env[0]? = fr2.env[0]? from succ_setVal_env_ne hvMul0.symm,
                show fr2.env[0]? = fr1.env[0]? from succ_setVal_env_ne hvIdx0.symm,
                show fr1.env[0]? = fr0.env[0]? from succ_setVal_env_ne hv10.symm]; simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
        (by exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hvMulLt]))
      subst heO
      have hst3 := step_call_ptrOffsetBytes_ds (regionLen := regionLen) (creations := creations) (I := I)
        (fr := fr3) (blk := blk0) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr3, fr2, fr1, fr0, frame0, hent0, h0], hSt 3 _ rfl, rfl⟩
        hmaO hoffOk hbase hidx (by simp [fr3, fr2, fr1, h0sz, hvOutLt])
      rw [Nat.mod_eq_of_lt hsum] at hst3
      let fr4 := (fr3.setVal vOut (.ptr (base + idx))).succ
      have hret : AtReturn fr4 (.ptr (base + idx)) :=
        atReturn_some_ds hnf (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hent0, h0])
          (by rw [← Array.getElem?_toList, hs0]; rfl) ht0 rfl
          (by simp [fr4, fr3, fr2, fr1, fr0, frame0]) (by simp [fr4, fr3, fr2, fr1, fr0, frame0])
          (by rw [hro]; exact succ_setVal_env_self (by simp [fr3, fr2, fr1, h0sz, hvOutLt]))
      exact ⟨fr0, s, w, fr4, hent, ((Steps.single hst0).trans (.single hst1)).trans (hst2.trans hst3), hret⟩

private theorem nIndexOob_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {oobN : FuncId} {rest : List Frame} {s : InterpState} {w : World}
    (hok : nIndexOobOk P oobN = true) :
    ExitsWith P (specHost regionLen creations) I oobN #[] #[] rest s w (.panic 50) := by
  unfold nIndexOobOk at hok
  cases hb : bodyOf P oobN with
  | none => rw [hb] at hok; cases hok
  | some b =>
    rw [hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblk0⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblk0; cases hblk0
    | some blk0 =>
      rw [h0] at hblk0; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
      obtain ⟨_, hst⟩ := hblk0
      split at hst; swap; · cases hst
      next sid0 v50 c50 sid1 vp sp1 panicN argsP effsP hs0 ht0 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
      obtain ⟨⟨⟨hv50Lt, hc50⟩, haP⟩, hbi⟩ := hst
      have hnf := simpleBody_noFlags hsb
      have hent0 := simpleBody_entry hsb
      have hent := enterSimpleBody0 (host := specHost regionLen creations) (I := I) (s := s) (w := w) hb hsb
      let fr0 := frame0 oobN b #[] s.cells.size
      have hSt : ∀ (k : Nat) st_k, (([⟨sid0, .define v50 (.const c50)⟩,
          ⟨sid1, .define vp (.call sp1 panicN argsP effsP)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
          blk0.statements[k]? = some st_k := by
        intro k st_k hk; rw [← Array.getElem?_toList, hs0]; exact hk
      have hst0 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0) (blk := blk0) (rest := rest) (s := s) (w := w)
        ⟨hnf, by simp [fr0, frame0, hent0, h0], hSt 0 _ rfl, rfl⟩
        (evalExpr_sconstInt (by decide) hc50) (by simp [fr0, frame0, hv50Lt])
      let fr1 := (fr0.setVal v50 (.int 50)).succ
      obtain ⟨f, ps, result, tyArgs, hf, hk, hps⟩ := builtinIs_spec hbi
      split at hps; swap; · cases hps
      next pty hpl =>
      have hps' : ps = #[pty] := Array.toList_inj.mp (by simpa using hpl)
      subst hps'
      obtain ⟨wt, hwt⟩ := Option.isSome_iff_exists.mp hps
      unfold callArgsIs argVals at haP
      simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at haP
      obtain ⟨hePE, haPL⟩ := haP
      subst hePE
      cases haP0 : argsP.toList with
      | nil => rw [haP0] at haPL; cases haPL
      | cons code restA =>
        cases restA with
        | cons _ _ => rw [haP0] at haPL; cases haPL
        | nil =>
          rw [haP0] at haPL; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at haPL
          have hargsEq : argsP = #[code] := Array.toList_inj.mp (by simpa using haP0)
          subst hargsEq
          have hexit := stepExits_panicCode (P := P) (host := specHost regionLen creations) (I := I)
            (fr := fr1) (blk := blk0) (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [fr1, fr0, frame0, hent0, h0], hSt 1 _ rfl, rfl⟩
            hf hk hwt (by rw [haPL]; exact succ_setVal_env_self (by simp [fr0, frame0, hv50Lt]))
          have hmod50 : ((50 : Int) % (Fe.Sem.wordMod : Int)).toNat = 50 := by decide
          rw [hmod50] at hexit
          exact .inr ⟨fr0, s, w, _, s, w, hent, .single hst0, hexit⟩

private theorem nPtrAt_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {ptrAtN : FuncId} {cSl base len idx : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : nPtrAtOk P ptrAtN = true)
    (hc : s.cells[cSl]? = some (some (.agg #[.ptr base, .int len])))
    (hlt : idx < len) (hbase : base < 2 ^ 256) (hlen : len < 2 ^ 256) (hsum : base + idx < 2 ^ 256) :
    ReturnsTo P (specHost regionLen creations) I ptrAtN #[.ref (.cell cSl []), .int idx] #[] rest s w
      (.ptr (base + idx)) s w := by
  have hidx : idx < 2 ^ 256 := Nat.lt_trans hlt hlen
  unfold nPtrAtOk at hok
  cases hb : bodyOf P ptrAtN with
  | none => rw [hb] at hok; cases hok
  | some b =>
    rw [hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblks⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblks; cases hblks
    | some blk0 =>
      cases h2 : b.blocks[2]? with
      | none => rw [h0, h2] at hblks; cases hblks
      | some blk2 =>
        cases h3 : b.blocks[3]? with
        | none => rw [h0, h2, h3] at hblks; cases hblks
        | some blk3 =>
          rw [h0, h2, h3] at hblks; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
          obtain ⟨⟨⟨⟨⟨_, hp2⟩, hp3⟩, hb0Ok⟩, hb2Ok⟩, hb3Ok⟩ := hblks
          split at hb0Ok; swap; · cases hb0Ok
          next sid0 vIdx fIdx sid1 vLen pl1 md1 sid2 vCmp lhs rhs cond thenT elseT hs0 ht0 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff] at hb0Ok
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvIdxLt, hvLenLt⟩, hvCmpLt⟩, hvIdx0⟩, hvIdx1⟩, hvLen0⟩, hvLen1⟩, hvLenIdx⟩,
              hvCmp0⟩, hvCmp1⟩, hfIdx⟩, hcap1⟩, hpl1B⟩, hpl1P⟩, hlhs⟩, hrhs⟩, htyIdx⟩, hcond⟩, helseB⟩, helseA⟩ := hb0Ok
          split at hb2Ok; swap; · cases hb2Ok
          next sidU1 vU1 cU1 sidU2 vU2 fU tgt2 hs2 ht2 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff] at hb2Ok
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hvU1Lt, hvU2Lt⟩, hvU10⟩, hvU11⟩, hvU20⟩, hvU21⟩, hcU1⟩, hfU⟩, htgt2B⟩, htgt2A⟩ := hb2Ok
          split at hb3Ok; swap; · cases hb3Ok
          next sidP vPtr pl0 md0 sidE vOut spE elemN argsE effsE ro hs3 ht3 =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hb3Ok
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hvPtrLt, hvOutLt⟩, hvPtr1⟩, hcap0⟩, hpl0B⟩, hpl0P⟩, helemOk⟩, haE⟩, hro⟩ := hb3Ok
          have hnf := simpleBody_noFlags hsb
          have hent0 := simpleBody_entry hsb
          have hvalLe := simpleBody_valLe hsb
          have hpl1PEq := projFieldIs_eq hpl1P
          have hpl0PEq := projFieldIs_eq hpl0P
          have hent := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
            (v0 := .ref (.cell cSl [])) (v1 := .int idx) (s := s) (w := w) hb hsb
            (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
          let fr0 := ((frame0 ptrAtN b #[] s.cells.size).setVal 0 (.ref (.cell cSl []))).setVal 1 (.int idx)
          have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
          have hSt0 : ∀ (k : Nat) st_k, (([⟨sid0, .define vIdx (.forward fIdx)⟩,
              ⟨sid1, .define vLen (.load pl1 md1)⟩,
              ⟨sid2, .define vCmp (.binary (.comp .gtEq) lhs rhs)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
              blk0.statements[k]? = some st_k := by
            intro k st_k hk; rw [← Array.getElem?_toList, hs0]; exact hk
          have hst0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
            (fr := fr0) (blk := blk0) (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [fr0, frame0, hent0, h0], hSt0 0 _ rfl, rfl⟩
            (by rw [hfIdx]; simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
            (by rw [h0sz]; exact hvIdxLt)
          let fr1 := (fr0.setVal vIdx (.int idx)).succ
          have hst1 := step_load_capField (host := specHost regionLen creations) (I := I) (fr := fr1) (blk := blk0)
            (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [fr1, fr0, frame0, hent0, h0], hSt0 1 _ rfl, rfl⟩
            (placeBase_capTarget_eq hpl1B) hpl1PEq (by rw [show fr1.env[0]? = fr0.env[0]? from succ_setVal_env_ne hvIdx0.symm]; simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
            hcap1 hc rfl rfl (by simp [fr1, h0sz, hvLenLt])
          let fr2 := (fr1.setVal vLen (.int len)).succ
          have hst2 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
            (fr := fr2) (blk := blk0) (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, h0], hSt0 2 _ rfl, rfl⟩
            (by rw [hlhs, show fr2.env[vIdx]? = fr1.env[vIdx]? from succ_setVal_env_ne hvLenIdx.symm]; exact succ_setVal_env_self (by rw [h0sz]; exact hvIdxLt))
            (by rw [hrhs]; exact succ_setVal_env_self (by simp [fr1, h0sz, hvLenLt]))
            (by rw [hlhs]; exact htyIdx) (by simp [fr2, fr1, h0sz, hvCmpLt])
          have hcmpF : Fe.Sem.IntTy.compare .gtEq (idx : Int) (len : Int) = false := by
            simp [Fe.Sem.IntTy.compare]; omega
          rw [hcmpF] at hst2
          let fr3 := (fr2.setVal vCmp (.bool false)).succ
          have hbr := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
            (fr := fr3) (blk := blk0) (tgtBlk := blk2) (cond := false) (rest := rest) (s := s) (w := w)
            hnf (by simp [fr3, fr2, fr1, fr0, frame0, hent0, h0]) (by rw [← Array.getElem?_toList, hs0]; rfl) rfl
            ht0 (by rw [hcond]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hvCmpLt]))
            (by simp [fr3, fr2, fr1, fr0, frame0, helseB, h2]) hp2 (by simp [helseA])
          simp only [Bool.false_eq_true, ↓reduceIte, helseB] at hbr
          let frB2 := fr3.jumpArgs 2 [] []
          have hSt2 : ∀ (k : Nat) st_k, (([⟨sidU1, .define vU1 (.const cU1)⟩,
              ⟨sidU2, .define vU2 (.forward fU)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
              blk2.statements[k]? = some st_k := by
            intro k st_k hk; rw [← Array.getElem?_toList, hs2]; exact hk
          have hstU1 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
            (fr := frB2) (blk := blk2) (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [frB2, fr3, fr2, fr1, fr0, frame0, h2], hSt2 0 _ rfl, rfl⟩
            hcU1 (by simp [frB2, fr3, fr2, fr1, h0sz, hvU1Lt])
          let frB2_1 := (frB2.setVal vU1 unitValue).succ
          have hstU2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
            (fr := frB2_1) (blk := blk2) (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, h2], hSt2 1 _ rfl, rfl⟩
            (by rw [hfU]; exact succ_setVal_env_self (by simp [frB2, fr3, fr2, fr1, h0sz, hvU1Lt]))
            (by simp [frB2_1, frB2, fr3, fr2, fr1, h0sz, hvU2Lt])
          let frB2_2 := (frB2_1.setVal vU2 unitValue).succ
          have hgt3 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
            (fr := frB2_2) (blk := blk2) (tgtBlk := blk3) (rest := rest) (s := s) (w := w)
            hnf (by simp [frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, h2])
            (by rw [← Array.getElem?_toList, hs2]; rfl) rfl
            ht2 (by rw [htgt2B]; exact h3) hp3 htgt2A
          rw [htgt2B] at hgt3
          let frB3 := frB2_2.jumpArgs 3 [] []
          have hSt3 : ∀ (k : Nat) st_k, (([⟨sidP, .define vPtr (.load pl0 md0)⟩,
              ⟨sidE, .define vOut (.call spE elemN argsE effsE)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
              blk3.statements[k]? = some st_k := by
            intro k st_k hk; rw [← Array.getElem?_toList, hs3]; exact hk
          have hfrB3_0 : frB3.env[0]? = some (some (.ref (.cell cSl []))) := by
            rw [show frB3.env[0]? = frB2_2.env[0]? from congrArg (·[0]?) (jumpArgs_nil_env frB2_2 3),
                show frB2_2.env[0]? = frB2_1.env[0]? from succ_setVal_env_ne hvU20.symm,
                show frB2_1.env[0]? = frB2.env[0]? from succ_setVal_env_ne hvU10.symm,
                show frB2.env[0]? = fr3.env[0]? from congrArg (·[0]?) (jumpArgs_nil_env fr3 2),
                show fr3.env[0]? = fr2.env[0]? from succ_setVal_env_ne hvCmp0.symm,
                show fr2.env[0]? = fr1.env[0]? from succ_setVal_env_ne hvLen0.symm,
                show fr1.env[0]? = fr0.env[0]? from succ_setVal_env_ne hvIdx0.symm]
            simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]
          have hfrB3_1 : frB3.env[1]? = some (some (.int idx)) := by
            rw [show frB3.env[1]? = frB2_2.env[1]? from congrArg (·[1]?) (jumpArgs_nil_env frB2_2 3),
                show frB2_2.env[1]? = frB2_1.env[1]? from succ_setVal_env_ne hvU21.symm,
                show frB2_1.env[1]? = frB2.env[1]? from succ_setVal_env_ne hvU11.symm,
                show frB2.env[1]? = fr3.env[1]? from congrArg (·[1]?) (jumpArgs_nil_env fr3 2),
                show fr3.env[1]? = fr2.env[1]? from succ_setVal_env_ne hvCmp1.symm,
                show fr2.env[1]? = fr1.env[1]? from succ_setVal_env_ne hvLen1.symm,
                show fr1.env[1]? = fr0.env[1]? from succ_setVal_env_ne hvIdx1.symm]
            simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]
          have hstP := step_load_capField (host := specHost regionLen creations) (I := I) (fr := frB3) (blk := blk3)
            (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, h3], hSt3 0 _ rfl, rfl⟩
            (placeBase_capTarget_eq hpl0B) hpl0PEq hfrB3_0 hcap0 hc rfl rfl (by simp [frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hvPtrLt])
          let frB3_1 := (frB3.setVal vPtr (.ptr base)).succ
          obtain ⟨heE, hmaE⟩ := mapM_args_2_ds (fr := frB3_1) haE
            (by exact succ_setVal_env_self (by simp [frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hvPtrLt]))
            (by rw [show frB3_1.env[1]? = frB3.env[1]? from succ_setVal_env_ne hvPtr1.symm]; exact hfrB3_1)
          subst heE
          have helemBody : (nBodyOf P elemN).isSome = true := by
            unfold nElemOk at helemOk
            cases hbe : bodyOf P elemN with | none => rw [hbe] at helemOk; cases helemOk | some _ => exact bodyOf_nBodyOf_isSome hbe
          have hstE := steps_call_body_define (host := specHost regionLen creations) (I := I)
            (rest := rest) (s := s) (w := w)
            ⟨hnf, by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, h3], hSt3 1 _ rfl, rfl⟩
            hmaE helemBody (by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hvOutLt])
            (by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0])
            (nElem_sound (regionLen := regionLen) (creations := creations) (I := I)
              (rest := { frB3_1 with work := [], pending := some ⟨.define vOut, #[]⟩ } :: rest)
              (s := s) (w := w) helemOk hbase hidx hsum)
          let frB3_2 := (frB3_1.setVal vOut (.ptr (base + idx))).succ
          have hret : AtReturn frB3_2 (.ptr (base + idx)) :=
            atReturn_some_ds hnf (by simp [frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, h3])
              (by rw [← Array.getElem?_toList, hs3]; rfl) ht3 rfl
              (by simp [frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0])
              (by simp [frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0])
              (by rw [hro]; exact succ_setVal_env_self (by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hvOutLt]))
          exact ⟨fr0, s, w, frB3_2, hent,
            ((Steps.single hst0).trans (hst1.trans ((Steps.single hst2).trans
              ((Steps.single hbr).trans ((Steps.single hstU1).trans ((Steps.single hstU2).trans
                ((Steps.single hgt3).trans (hstP.trans hstE)))))))), hret⟩

private theorem nMemSliceGet_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {getN : FuncId} {cSl base len idx : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : nMemSliceGetOk P getN = true)
    (hc : s.cells[cSl]? = some (some (.agg #[.ptr base, .int len])))
    (hbase : base < 2 ^ 256) (hlen : len < 2 ^ 256) (_hidx : idx < 2 ^ 256)
    (hfit : idx < len → base + idx < 2 ^ 256 ∧ base + idx + 1 ≤ w.memory.size) :
    (idx < len → ReturnsTo P (specHost regionLen creations) I getN #[.ref (.cell cSl []), .int idx] #[] rest s w
      (.variant 1 #[.int (w.memory.get! (base + idx)).toNat]) s w) ∧
    (len ≤ idx → ReturnsTo P (specHost regionLen creations) I getN #[.ref (.cell cSl []), .int idx] #[] rest s w
      (.variant 0 #[]) s w) := by
  unfold nMemSliceGetOk at hok
  cases hb : bodyOf P getN with
  | none => rw [hb] at hok; cases hok
  | some b =>
    rw [hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblks⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblks; cases hblks
    | some blk0 =>
      cases h1 : b.blocks[1]? with
      | none => rw [h0, h1] at hblks; cases hblks
      | some blk1 =>
        cases h2 : b.blocks[2]? with
        | none => rw [h0, h1, h2] at hblks; cases hblks
        | some blk2 =>
          cases h3 : b.blocks[3]? with
          | none => rw [h0, h1, h2, h3] at hblks; cases hblks
          | some blk3 =>
            rw [h0, h1, h2, h3] at hblks; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
            obtain ⟨⟨⟨⟨⟨⟨⟨_, hp1⟩, hp2⟩, hp3⟩, hb0Ok⟩, hb1Ok⟩, hb2Ok⟩, hb3Ok⟩ := hblks
            split at hb0Ok; swap; · cases hb0Ok
            next sid0 vIdx fIdx sid1 vLen pl1 md1 sid2 vCmp lhs rhs cond thenT elseT hs0 ht0 =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff] at hb0Ok
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvIdxLt, hvLenLt⟩, hvCmpLt⟩, hvIdx0⟩, hvIdx1⟩, hvLen0⟩, hvLen1⟩, hvLenIdx⟩,
                hvCmp0⟩, hvCmp1⟩, hfIdx⟩, hcap1⟩, hpl1B⟩, hpl1P⟩, hlhs⟩, hrhs⟩, htyIdx⟩, hcond⟩, hthenB⟩, hthenA⟩,
                helseB⟩, helseA⟩ := hb0Ok
            have hnf := simpleBody_noFlags hsb
            have hent0 := simpleBody_entry hsb
            have hvalLe := simpleBody_valLe hsb
            have hpl1PEq := projFieldIs_eq hpl1P
            have hent := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
              (v0 := .ref (.cell cSl [])) (v1 := .int idx) (s := s) (w := w) hb hsb
              (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
            let fr0 := ((frame0 getN b #[] s.cells.size).setVal 0 (.ref (.cell cSl []))).setVal 1 (.int idx)
            have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
            have hSt0 : ∀ (k : Nat) st_k, (([⟨sid0, .define vIdx (.forward fIdx)⟩,
                ⟨sid1, .define vLen (.load pl1 md1)⟩,
                ⟨sid2, .define vCmp (.binary (.comp .gtEq) lhs rhs)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
                blk0.statements[k]? = some st_k := by
              intro k st_k hk; rw [← Array.getElem?_toList, hs0]; exact hk
            have hst0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
              (fr := fr0) (blk := blk0) (rest := rest) (s := s) (w := w)
              ⟨hnf, by simp [fr0, frame0, hent0, h0], hSt0 0 _ rfl, rfl⟩
              (by rw [hfIdx]; simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
              (by rw [h0sz]; exact hvIdxLt)
            let fr1 := (fr0.setVal vIdx (.int idx)).succ
            have hst1 := step_load_capField (host := specHost regionLen creations) (I := I) (fr := fr1) (blk := blk0)
              (rest := rest) (s := s) (w := w)
              ⟨hnf, by simp [fr1, fr0, frame0, hent0, h0], hSt0 1 _ rfl, rfl⟩
              (placeBase_capTarget_eq hpl1B) hpl1PEq (by rw [show fr1.env[0]? = fr0.env[0]? from succ_setVal_env_ne hvIdx0.symm]; simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
              hcap1 hc rfl rfl (by simp [fr1, h0sz, hvLenLt])
            let fr2 := (fr1.setVal vLen (.int len)).succ
            have hst2 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
              (fr := fr2) (blk := blk0) (rest := rest) (s := s) (w := w)
              ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, h0], hSt0 2 _ rfl, rfl⟩
              (by rw [hlhs, show fr2.env[vIdx]? = fr1.env[vIdx]? from succ_setVal_env_ne hvLenIdx.symm]; exact succ_setVal_env_self (by rw [h0sz]; exact hvIdxLt))
              (by rw [hrhs]; exact succ_setVal_env_self (by simp [fr1, h0sz, hvLenLt]))
              (by rw [hlhs]; exact htyIdx) (by simp [fr2, fr1, h0sz, hvCmpLt])
            constructor
            · intro hlt
              have hcmpF : Fe.Sem.IntTy.compare .gtEq (idx : Int) (len : Int) = false := by
                simp [Fe.Sem.IntTy.compare]; omega
              rw [hcmpF] at hst2
              let fr3 := (fr2.setVal vCmp (.bool false)).succ
              have hbr := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr3) (blk := blk0) (tgtBlk := blk2) (cond := false) (rest := rest) (s := s) (w := w)
                hnf (by simp [fr3, fr2, fr1, fr0, frame0, hent0, h0]) (by rw [← Array.getElem?_toList, hs0]; rfl) rfl
                ht0 (by rw [hcond]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hvCmpLt]))
                (by simp [fr3, fr2, fr1, fr0, frame0, helseB, h2]) hp2 (by simp [helseA])
              simp only [Bool.false_eq_true, ↓reduceIte, helseB] at hbr
              let frB2 := fr3.jumpArgs 2 [] []
              split at hb2Ok; swap; · cases hb2Ok
              next sidU1 vU1 cU1 sidU2 vU2 fU tgt2 hs2 ht2 =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff] at hb2Ok
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hvU1Lt, hvU2Lt⟩, hvU10⟩, hvU11⟩, hvU20⟩, hvU21⟩, hcU1⟩, hfU⟩, htgt2B⟩, htgt2A⟩ := hb2Ok
              have hSt2 : ∀ (k : Nat) st_k, (([⟨sidU1, .define vU1 (.const cU1)⟩,
                  ⟨sidU2, .define vU2 (.forward fU)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
                  blk2.statements[k]? = some st_k := by
                intro k st_k hk; rw [← Array.getElem?_toList, hs2]; exact hk
              have hstU1 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
                (fr := frB2) (blk := blk2) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [frB2, fr3, fr2, fr1, fr0, frame0, h2], hSt2 0 _ rfl, rfl⟩
                hcU1 (by simp [frB2, fr3, fr2, fr1, h0sz, hvU1Lt])
              let frB2_1 := (frB2.setVal vU1 unitValue).succ
              have hstU2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                (fr := frB2_1) (blk := blk2) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, h2], hSt2 1 _ rfl, rfl⟩
                (by rw [hfU]; exact succ_setVal_env_self (by simp [frB2, fr3, fr2, fr1, h0sz, hvU1Lt]))
                (by simp [frB2_1, frB2, fr3, fr2, fr1, h0sz, hvU2Lt])
              let frB2_2 := (frB2_1.setVal vU2 unitValue).succ
              have hgt3 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                (fr := frB2_2) (blk := blk2) (tgtBlk := blk3) (rest := rest) (s := s) (w := w)
                hnf (by simp [frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, h2])
                (by rw [← Array.getElem?_toList, hs2]; rfl) rfl
                ht2 (by rw [htgt2B]; exact h3) hp3 htgt2A
              rw [htgt2B] at hgt3
              let frB3 := frB2_2.jumpArgs 3 [] []
              split at hb3Ok; swap; · cases hb3Ok
              next sidP vPtr spP ptrAtN argsP effsP sidB vByte plD mdD sidS vSome enTy fsS ro hs3 ht3 =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff] at hb3Ok
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hvPtrLt, hvByteLt⟩, hvSomeLt⟩, hptrOk⟩, haP⟩, hplDB⟩, hplDP⟩, hptrTy⟩, hfsS⟩, hro⟩ := hb3Ok
              have hSt3 : ∀ (k : Nat) st_k, (([⟨sidP, .define vPtr (.call spP ptrAtN argsP effsP)⟩,
                  ⟨sidB, .define vByte (.load plD mdD)⟩,
                  ⟨sidS, .define vSome (.enumMake enTy 1 fsS)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
                  blk3.statements[k]? = some st_k := by
                intro k st_k hk; rw [← Array.getElem?_toList, hs3]; exact hk
              have hfrB3_0 : frB3.env[0]? = some (some (.ref (.cell cSl []))) := by
                rw [show frB3.env[0]? = frB2_2.env[0]? from congrArg (·[0]?) (jumpArgs_nil_env frB2_2 3),
                    show frB2_2.env[0]? = frB2_1.env[0]? from succ_setVal_env_ne hvU20.symm,
                    show frB2_1.env[0]? = frB2.env[0]? from succ_setVal_env_ne hvU10.symm,
                    show frB2.env[0]? = fr3.env[0]? from congrArg (·[0]?) (jumpArgs_nil_env fr3 2),
                    show fr3.env[0]? = fr2.env[0]? from succ_setVal_env_ne hvCmp0.symm,
                    show fr2.env[0]? = fr1.env[0]? from succ_setVal_env_ne hvLen0.symm,
                    show fr1.env[0]? = fr0.env[0]? from succ_setVal_env_ne hvIdx0.symm]
                simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]
              have hfrB3_1 : frB3.env[1]? = some (some (.int idx)) := by
                rw [show frB3.env[1]? = frB2_2.env[1]? from congrArg (·[1]?) (jumpArgs_nil_env frB2_2 3),
                    show frB2_2.env[1]? = frB2_1.env[1]? from succ_setVal_env_ne hvU21.symm,
                    show frB2_1.env[1]? = frB2.env[1]? from succ_setVal_env_ne hvU11.symm,
                    show frB2.env[1]? = fr3.env[1]? from congrArg (·[1]?) (jumpArgs_nil_env fr3 2),
                    show fr3.env[1]? = fr2.env[1]? from succ_setVal_env_ne hvCmp1.symm,
                    show fr2.env[1]? = fr1.env[1]? from succ_setVal_env_ne hvLen1.symm,
                    show fr1.env[1]? = fr0.env[1]? from succ_setVal_env_ne hvIdx1.symm]
                simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]
              obtain ⟨heP, hmaP⟩ := mapM_args_2_ds (fr := frB3) haP hfrB3_0 hfrB3_1
              subst heP
              obtain ⟨hsumLt, hmemFit⟩ := hfit hlt
              have hptrBody : (nBodyOf P ptrAtN).isSome = true := by
                unfold nPtrAtOk at hptrOk
                cases hbp : bodyOf P ptrAtN with | none => rw [hbp] at hptrOk; cases hptrOk | some _ => exact bodyOf_nBodyOf_isSome hbp
              have hstP := steps_call_body_define (host := specHost regionLen creations) (I := I)
                (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, h3], hSt3 0 _ rfl, rfl⟩
                hmaP hptrBody (by simp [frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hvPtrLt])
                (by simp [frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0])
                (nPtrAt_sound (regionLen := regionLen) (creations := creations) (I := I)
                  (rest := { frB3 with work := [], pending := some ⟨.define vPtr, #[]⟩ } :: rest)
                  (w := w) hptrOk hc hlt hbase hlen hsumLt)
              let frB3_1 := (frB3.setVal vPtr (.ptr (base + idx))).succ
              cases hviP : b.values[vPtr]? with
              | none => rw [hviP] at hptrTy; cases hptrTy
              | some viP =>
                rw [hviP] at hptrTy; dsimp only at hptrTy
                cases htiP : P.types[viP.ty]? with
                | none => rw [htiP] at hptrTy; cases hptrTy
                | some tiP =>
                  rw [htiP] at hptrTy; dsimp only at hptrTy
                  cases htkP : tiP.kind with
                  | ptr pty spc =>
                    cases spc <;> try (rw [htkP] at hptrTy; cases hptrTy)
                    rw [htkP] at hptrTy; dsimp only at hptrTy; simp only [Bool.and_eq_true, beq_iff_eq] at hptrTy
                    obtain ⟨hplDT, hpiOk⟩ := hptrTy
                    cases hpi : P.types[pty]? with
                    | none => rw [hpi] at hpiOk; cases hpiOk
                    | some pi =>
                      rw [hpi] at hpiOk; dsimp only at hpiOk; simp only [Bool.and_eq_true, beq_iff_eq] at hpiOk
                      obtain ⟨hpk, hpmem⟩ := hpiOk
                      have hpk' : pi.kind = .int 8 false := by
                        cases hkp : pi.kind with
                        | int bw sg =>
                          rw [hkp] at hpk
                          cases sg with
                          | true => cases hpk
                          | false =>
                            have hw8 : bw = 8 := by
                              have : (bw == 8) = true := by simpa [BEq.beq] using hpk
                              exact beq_iff_eq.mp this
                            subst hw8; rfl
                        | _ => rw [hkp] at hpk; cases hpk
                      have hstB := step_load_deref_u8 (regionLen := regionLen) (creations := creations) (I := I)
                        (fr := frB3_1) (blk := blk3) (rest := rest) (s := s) (w := w)
                        ⟨hnf, by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, h3], hSt3 1 _ rfl, rfl⟩
                        (placeBase_deref_eq hplDB) hplDP hplDT
                        (by exact succ_setVal_env_self (by simp [frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hvPtrLt]))
                        hviP htiP htkP hpi hpk' hpmem hmemFit
                        (by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hvByteLt])
                      let frB3_2 := (frB3_1.setVal vByte (.int (w.memory.get! (base + idx)).toNat)).succ
                      cases hfsL : fsS.toList with
                      | nil => rw [hfsL] at hfsS; cases hfsS
                      | cons f0 frest =>
                        cases frest with
                        | cons _ _ => rw [hfsL] at hfsS; cases hfsS
                        | nil =>
                          rw [hfsL] at hfsS; simp only [beq_iff_eq] at hfsS
                          have hfsEq : fsS = #[f0] := Array.toList_inj.mp (by simpa using hfsL)
                          subst hfsEq
                          have hstS := step_define_enumMake_1 (P := P) (host := specHost regionLen creations) (I := I)
                            (fr := frB3_2) (blk := blk3) (rest := rest) (s := s) (w := w)
                            ⟨hnf, by simp [frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, h3], hSt3 2 _ rfl, rfl⟩
                            (by rw [hfsS]; exact succ_setVal_env_self (by simp [frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hvByteLt]))
                            (by simp [frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hvSomeLt])
                          let frB3_3 := (frB3_2.setVal vSome (.variant 1 #[.int (w.memory.get! (base + idx)).toNat])).succ
                          have hret : AtReturn frB3_3 (.variant 1 #[.int (w.memory.get! (base + idx)).toNat]) :=
                            atReturn_some_ds hnf (by simp [frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0, h3])
                              (by rw [← Array.getElem?_toList, hs3]; rfl) ht3 rfl
                              (by simp [frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0])
                              (by simp [frB3_3, frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, fr0, frame0])
                              (by rw [hro]; exact succ_setVal_env_self (by simp [frB3_2, frB3_1, frB3, frB2_2, frB2_1, frB2, fr3, fr2, fr1, h0sz, hvSomeLt]))
                          exact ⟨fr0, s, w, frB3_3, hent,
                            ((Steps.single hst0).trans (hst1.trans ((Steps.single hst2).trans
                              ((Steps.single hbr).trans ((Steps.single hstU1).trans ((Steps.single hstU2).trans
                                ((Steps.single hgt3).trans (hstP.trans (hstB.trans (.single hstS)))))))))), hret⟩
                  | _ => rw [htkP] at hptrTy; cases hptrTy
            · intro hge
              have hcmpT : Fe.Sem.IntTy.compare .gtEq (idx : Int) (len : Int) = true := by
                simp [Fe.Sem.IntTy.compare]; omega
              rw [hcmpT] at hst2
              let fr3 := (fr2.setVal vCmp (.bool true)).succ
              have hbr := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                (fr := fr3) (blk := blk0) (tgtBlk := blk1) (cond := true) (rest := rest) (s := s) (w := w)
                hnf (by simp [fr3, fr2, fr1, fr0, frame0, hent0, h0]) (by rw [← Array.getElem?_toList, hs0]; rfl) rfl
                ht0 (by rw [hcond]; exact succ_setVal_env_self (by simp [fr2, fr1, h0sz, hvCmpLt]))
                (by simp [fr3, fr2, fr1, fr0, frame0, hthenB, h1]) hp1 (by simp [hthenA])
              simp only [↓reduceIte, hthenB] at hbr
              let frB1 := fr3.jumpArgs 1 [] []
              split at hb1Ok; swap; · cases hb1Ok
              next sidN vNone enTy fsN ro hs1 ht1 =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff, beq_iff_eq] at hb1Ok
              obtain ⟨⟨hvNoneLt, hfsNE⟩, hro⟩ := hb1Ok
              subst hfsNE
              have hstN := step_define_enumMake_0 (P := P) (host := specHost regionLen creations) (I := I)
                (fr := frB1) (blk := blk1) (rest := rest) (s := s) (w := w)
                ⟨hnf, by simp [frB1, fr3, fr2, fr1, fr0, frame0, h1],
                  by rw [← Array.getElem?_toList, hs1]; rfl, rfl⟩
                (by simp [frB1, fr3, fr2, fr1, h0sz, hvNoneLt])
              let frB1_1 := (frB1.setVal vNone (.variant 0 #[])).succ
              have hret : AtReturn frB1_1 (.variant 0 #[]) :=
                atReturn_some_ds hnf (by simp [frB1_1, frB1, fr3, fr2, fr1, fr0, frame0, h1])
                  (by rw [← Array.getElem?_toList, hs1]; rfl) ht1 rfl
                  (by simp [frB1_1, frB1, fr3, fr2, fr1, fr0, frame0])
                  (by simp [frB1_1, frB1, fr3, fr2, fr1, fr0, frame0])
                  (by rw [hro]; exact succ_setVal_env_self (by simp [frB1, fr3, fr2, fr1, h0sz, hvNoneLt]))
              exact ⟨fr0, s, w, frB1_1, hent,
                ((Steps.single hst0).trans (hst1.trans ((Steps.single hst2).trans
                  ((Steps.single hbr).trans (.single hstN))))), hret⟩

private theorem nMemSliceByteAt_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {baN : FuncId} {cSl base len idx : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hok : nMemSliceByteAtOk P baN = true)
    (hc : s.cells[cSl]? = some (some (.agg #[.ptr base, .int len])))
    (hbase : base < 2 ^ 256) (hlen : len < 2 ^ 256) (hidx : idx < 2 ^ 256)
    (hfit : idx < len → base + idx < 2 ^ 256 ∧ base + idx + 1 ≤ w.memory.size) :
    (idx < len → ReturnsTo P (specHost regionLen creations) I baN #[.ref (.cell cSl []), .int idx] #[] rest s w
      (.int (w.memory.get! (base + idx)).toNat) s w) ∧
    (len ≤ idx → ExitsWith P (specHost regionLen creations) I baN #[.ref (.cell cSl []), .int idx] #[] rest s w
      (.panic 50)) := by
  unfold nMemSliceByteAtOk at hok
  cases hb : bodyOf P baN with
  | none => rw [hb] at hok; cases hok
  | some b =>
    rw [hb] at hok; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hsb, _⟩, hblks⟩ := hok
    cases h0 : b.blocks[0]? with
    | none => rw [h0] at hblks; cases hblks
    | some blk0 =>
      cases h1 : b.blocks[1]? with
      | none => rw [h0, h1] at hblks; cases hblks
      | some blk1 =>
        cases h2 : b.blocks[2]? with
        | none => rw [h0, h1, h2] at hblks; cases hblks
        | some blk2 =>
          cases h3 : b.blocks[3]? with
          | none => rw [h0, h1, h2, h3] at hblks; cases hblks
          | some blk3 =>
            rw [h0, h1, h2, h3] at hblks; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblks
            obtain ⟨⟨⟨⟨⟨_, hp1⟩, hp2⟩, hp3⟩, hb0Ok⟩, hb3Ok⟩ := hblks
            split at hb0Ok; swap; · cases hb0Ok
            next sid0 vOpt sp0 getN argsG effsG mv enTy casesA hs0 ht0 =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb0Ok
            obtain ⟨⟨⟨⟨⟨⟨hvOptLt, hmv⟩, hvOptTy⟩, hgetOk⟩, haG⟩, hcasesOk⟩, hb2Ok⟩ := hb0Ok
            cases hviOpt : b.values[vOpt]? with
            | none => rw [hviOpt] at hvOptTy; cases hvOptTy
            | some viOpt =>
              rw [hviOpt] at hvOptTy
              obtain ⟨tiOpt, htiOpt⟩ := Option.isSome_iff_exists.mp hvOptTy
              split at hcasesOk; swap; · cases hcasesOk
              next c1 c0 hcasesL =>
              simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hcasesOk
              obtain ⟨⟨⟨⟨⟨hc1v, hc1b⟩, hc1a⟩, hc0v⟩, hc0b⟩, hc0a⟩ := hcasesOk
              have hnf := simpleBody_noFlags hsb
              have hent0 := simpleBody_entry hsb
              have hvalLe := simpleBody_valLe hsb
              have hent := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
                (v0 := .ref (.cell cSl [])) (v1 := .int idx) (s := s) (w := w) hb hsb
                (fun i hi hc' => by (have hi0 : i = 0 := by simpa using hc'); subst hi0; exact ⟨_, rfl⟩)
              let fr0 := ((frame0 baN b #[] s.cells.size).setVal 0 (.ref (.cell cSl []))).setVal 1 (.int idx)
              have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
              have hSt0 : blk0.statements[0]? = some ⟨sid0, .define vOpt (.call sp0 getN argsG effsG)⟩ := by
                rw [← Array.getElem?_toList, hs0]; rfl
              obtain ⟨heG, hmaG⟩ := mapM_args_2_ds (fr := fr0) haG
                (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                (by simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
              subst heG
              have hgetBody : (nBodyOf P getN).isSome = true := by
                unfold nMemSliceGetOk at hgetOk
                cases hbg : bodyOf P getN with | none => rw [hbg] at hgetOk; cases hgetOk | some _ => exact bodyOf_nBodyOf_isSome hbg
              have hgetS := nMemSliceGet_sound (regionLen := regionLen) (creations := creations) (I := I)
                (rest := { fr0 with work := [], pending := some ⟨.define vOpt, #[]⟩ } :: rest) hgetOk hc hbase hlen hidx hfit
              constructor
              · intro hlt
                have hst0 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                  ⟨hnf, by simp [fr0, frame0, hent0, h0], hSt0, rfl⟩
                  hmaG hgetBody (by rw [h0sz]; exact hvOptLt) (by simp [fr0, frame0]) (hgetS.1 hlt)
                let fr1 := (fr0.setVal vOpt (.variant 1 #[.int (w.memory.get! (base + idx)).toNat])).succ
                have hmatch : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w
                    ⟨fr1.jumpArgs 2 [] [] :: rest⟩ s w := by
                  have hatT : AtTerm fr1 blk0 := ⟨hnf, by simp [fr1, fr0, frame0, hent0, h0], by rw [← Array.getElem?_toList, hs0]; rfl, rfl⟩
                  have hfind : casesA.find? (fun c => c.variant == 1) = some c1 := by
                    rw [← Array.find?_toList, hcasesL]; simp [hc1v]
                  have hstep := stepTo_matchEnum (P := P) (host := specHost regionLen creations) (I := I) (rest := rest) (s := s) (w := w)
                    (vs := []) (target := c1.target) (blkT := blk2) hatT ht0
                    (by rw [hmv]; exact succ_setVal_env_self (by rw [h0sz]; exact hvOptLt))
                    (by simp [fr1, fr0, frame0, hmv, hviOpt]) htiOpt
                    (by rw [hfind]; rfl) (by simp [fr1, fr0, frame0, hc1b, h2])
                    (by simp [hp2, hc1a]) (by simp [hp2]) (by simp [hc1a])
                    (fun j o v ho _ => by simp [hc1a] at ho)
                  simpa [hc1b, hp2] using hstep
                let frB2 := fr1.jumpArgs 2 [] []
                split at hb2Ok; swap; · cases hb2Ok
                next sidB0 vB0 pv0 pth0 sidB1 vB1 f1 sidB2 vB2 f2 tgt2 ro hs2 ht2 hs1 ht1 =>
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff] at hb2Ok
                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hvB0Lt, hvB1Lt⟩, hvB2Lt⟩, hpv0⟩, hpth0⟩, hf1⟩, hf2⟩, htgtB⟩, htgtA⟩, hro⟩ := hb2Ok
                have hSt2 : ∀ (k : Nat) st_k, (([⟨sidB0, .define vB0 (.projectValue pv0 pth0)⟩,
                    ⟨sidB1, .define vB1 (.forward f1)⟩,
                    ⟨sidB2, .define vB2 (.forward f2)⟩] : List Fe.IR.Statement)[k]? = some st_k) →
                    blk2.statements[k]? = some st_k := by
                  intro k st_k hk; rw [← Array.getElem?_toList, hs2]; exact hk
                have hpth0' : pth0 = #[Step.variantField 1 0] := by
                  cases hpl : pth0.toList with
                  | nil =>
                    have hpe : pth0 = #[] := by have := congrArg List.toArray hpl; simpa using this
                    subst hpe; cases hpth0
                  | cons s0 stl =>
                    cases stl with
                    | cons s1 stl2 =>
                      have hpe : pth0 = (s0 :: s1 :: stl2).toArray := by have := congrArg List.toArray hpl; simpa using this
                      subst hpe; cases hpth0
                    | nil =>
                      have hpe : pth0 = #[s0] := by have := congrArg List.toArray hpl; simpa using this
                      subst hpe
                      cases s0 with
                      | variantField v f =>
                        cases v with
                        | zero => cases hpth0
                        | succ v' =>
                          cases v' with
                          | succ _ => cases hpth0
                          | zero =>
                            cases f with
                            | zero => rfl
                            | succ _ => cases hpth0
                      | _ => cases hpth0
                subst hpth0'
                have hstB0 := stepTo_projectVariant_local (P := P) (host := specHost regionLen creations) (I := I)
                  (fr := frB2) (blk := blk2) (rest := rest) (s := s) (w := w)
                  ⟨hnf, by simp [frB2, fr1, fr0, frame0, h2], hSt2 0 _ rfl, rfl⟩
                  (by rw [hpv0]; exact succ_setVal_env_self (by rw [h0sz]; exact hvOptLt)) rfl
                  (by simp [frB2, fr1, h0sz, hvB0Lt])
                let frB2_1 := (frB2.setVal vB0 (.int (w.memory.get! (base + idx)).toNat)).succ
                have hstB1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                  (fr := frB2_1) (blk := blk2) (rest := rest) (s := s) (w := w)
                  ⟨hnf, by simp [frB2_1, frB2, fr1, fr0, frame0, h2], hSt2 1 _ rfl, rfl⟩
                  (by rw [hf1]; exact succ_setVal_env_self (by simp [frB2, fr1, h0sz, hvB0Lt]))
                  (by simp [frB2_1, frB2, fr1, h0sz, hvB1Lt])
                let frB2_2 := (frB2_1.setVal vB1 (.int (w.memory.get! (base + idx)).toNat)).succ
                have hstB2 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                  (fr := frB2_2) (blk := blk2) (rest := rest) (s := s) (w := w)
                  ⟨hnf, by simp [frB2_2, frB2_1, frB2, fr1, fr0, frame0, h2], hSt2 2 _ rfl, rfl⟩
                  (by rw [hf2]; exact succ_setVal_env_self (by simp [frB2_1, frB2, fr1, h0sz, hvB1Lt]))
                  (by simp [frB2_2, frB2_1, frB2, fr1, h0sz, hvB2Lt])
                let frB2_3 := (frB2_2.setVal vB2 (.int (w.memory.get! (base + idx)).toNat)).succ
                have hgt1 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
                  (fr := frB2_3) (blk := blk2) (tgtBlk := blk1) (rest := rest) (s := s) (w := w)
                  hnf (by simp [frB2_3, frB2_2, frB2_1, frB2, fr1, fr0, frame0, h2])
                  (by rw [← Array.getElem?_toList, hs2]; rfl) rfl
                  ht2 (by rw [htgtB]; exact h1) hp1 htgtA
                rw [htgtB] at hgt1
                let frB1 := frB2_3.jumpArgs 1 [] []
                have hret : AtReturn frB1 (.int (w.memory.get! (base + idx)).toNat) :=
                  atReturn_some_ds hnf (by simp [frB1, frB2_3, frB2_2, frB2_1, frB2, fr1, fr0, frame0, h1])
                    (by rw [← Array.getElem?_toList, hs1]; rfl) ht1 rfl
                    (by simp [frB1, frB2_3, frB2_2, frB2_1, frB2, fr1, fr0, frame0])
                    (by simp [frB1, frB2_3, frB2_2, frB2_1, frB2, fr1, fr0, frame0])
                    (by rw [hro, show frB1.env = frB2_3.env from jumpArgs_nil_env frB2_3 1]; exact succ_setVal_env_self (by simp [frB2_2, frB2_1, frB2, fr1, h0sz, hvB2Lt]))
                exact ⟨fr0, s, w, frB1, hent,
                  hst0.trans ((Steps.single hmatch).trans ((Steps.single hstB0).trans
                    ((Steps.single hstB1).trans ((Steps.single hstB2).trans (.single hgt1))))), hret⟩
              · intro hge
                have hst0 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                  ⟨hnf, by simp [fr0, frame0, hent0, h0], hSt0, rfl⟩
                  hmaG hgetBody (by rw [h0sz]; exact hvOptLt) (by simp [fr0, frame0]) (hgetS.2 hge)
                let fr1 := (fr0.setVal vOpt (.variant 0 #[])).succ
                have hmatch : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w
                    ⟨fr1.jumpArgs 3 [] [] :: rest⟩ s w := by
                  have hatT : AtTerm fr1 blk0 := ⟨hnf, by simp [fr1, fr0, frame0, hent0, h0], by rw [← Array.getElem?_toList, hs0]; rfl, rfl⟩
                  have hfind : casesA.find? (fun c => c.variant == 0) = some c0 := by
                    rw [← Array.find?_toList, hcasesL]; simp [hc1v, hc0v]
                  have hstep := stepTo_matchEnum (P := P) (host := specHost regionLen creations) (I := I) (rest := rest) (s := s) (w := w)
                    (vs := []) (target := c0.target) (blkT := blk3) hatT ht0
                    (by rw [hmv]; exact succ_setVal_env_self (by rw [h0sz]; exact hvOptLt))
                    (by simp [fr1, fr0, frame0, hmv, hviOpt]) htiOpt
                    (by rw [hfind]; rfl) (by simp [fr1, fr0, frame0, hc0b, h3])
                    (by simp [hp3, hc0a]) (by simp [hp3]) (by simp [hc0a])
                    (fun j o v ho _ => by simp [hc0a] at ho)
                  simpa [hc0b, hp3] using hstep
                let frB3 := fr1.jumpArgs 3 [] []
                split at hb3Ok; swap; · cases hb3Ok
                next sidO vO spO oobN argsO effsO hs3 ht3 =>
                simp only [Bool.and_eq_true, Array.isEmpty_iff] at hb3Ok
                obtain ⟨⟨haOE, heOE⟩, hoobOk⟩ := hb3Ok
                subst haOE; subst heOE
                have hoobBody : (nBodyOf P oobN).isSome = true := by
                  unfold nIndexOobOk at hoobOk
                  cases hbo : bodyOf P oobN with | none => rw [hbo] at hoobOk; cases hoobOk | some _ => exact bodyOf_nBodyOf_isSome hbo
                have hSt3 : blk3.statements[0]? = some ⟨sidO, .define vO (.call spO oobN #[] #[])⟩ := by
                  rw [← Array.getElem?_toList, hs3]; rfl
                obtain ⟨mE, sE, wE, hstE, hexitE⟩ := steps_call_body_exit (host := specHost regionLen creations) (I := I)
                  (fr := frB3) (blk := blk3) (rest := rest) (s := s) (w := w)
                  ⟨hnf, by simp [frB3, fr1, fr0, frame0, h3], hSt3, rfl⟩
                  (by simp [Array.mapM_eq_mapM_toList]) hoobBody (nIndexOob_sound hoobOk)
                exact .inr ⟨fr0, s, w, mE, sE, wE, hent, hst0.trans ((Steps.single hmatch).trans hstE), hexitE⟩

/-! ## Section 6: Top-Level Soundness (`bytesByteAtRec_sound`) -/

/-- Soundness for `core::abi::Bytes::byte_at` (`bytesByteAtRecOk`). -/
theorem bytesByteAtRec_sound {B : Budgets} {P : Program} {S : HSection} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {r : FnRec} {fid : FuncId}
    {args : Array Value} {effects : Array (Nat × Ref)} {vs : List Fe.Sonatina.H.Val}
    {rest : List Frame} {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : bytesByteAtRecOk P S.module r = true) (hfid : r.func? = some fid)
    (ha : ArgsRelB G s r args effects vs) (hrel : StRel G s w st)
    (hrun : ExecFunc S I r.symbol vs st o) :
    (∀ vals hs', o = .ret vals hs' → ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → QuietB rest → ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧
        OutMatches out e) := by
  unfold bytesByteAtRecOk at hok
  generalize horig : r.origin = orig at hok
  generalize hparams : r.params = ps at hok
  generalize hret : r.ret = rt at hok
  split at hok; swap; · cases hok
  rename_i fid'
  have hfidEq : fid = fid' := by simp [FnRec.func?, horig] at hfid; exact hfid.symm
  subst hfidEq
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hnOk, huOk⟩ := hok
  obtain ⟨hszA, hszV, hinRel, heffOk⟩ := ha
  have harity : r.arity = 2 := by simp [FnRec.arity, horig]
  rw [harity] at hszA
  rw [hparams] at hszV
  cases vs with
  | nil => simp at hszV
  | cons hv0 vr1 =>
    cases vr1 with
    | nil => simp at hszV
    | cons hv1 vr2 =>
      cases vr2 with
      | cons _ _ => simp at hszV
      | nil =>
        have hin0 := hinRel 0 ⟨.param 0, .snap .dynString⟩ hv0 (by simp [hparams]) rfl
        have hin1 := hinRel 1 ⟨.param 1, .word 256 false⟩ hv1 (by simp [hparams]) rfl
        simp only [InputRelB] at hin0 hin1
        obtain ⟨a0, ha0, hvr0⟩ := hin0
        obtain ⟨a1, ha1, hvr1⟩ := hin1
        have hargsEq : args = #[a0, a1] := by
          cases hL : args.toList with
          | nil =>
            have : args.size = 0 := by rw [← Array.length_toList, hL]; rfl
            omega
          | cons x0 r1 =>
            cases r1 with
            | nil =>
              have : args.size = 1 := by rw [← Array.length_toList, hL]; rfl
              omega
            | cons x1 r2 =>
              cases r2 with
              | cons _ _ =>
                have : args.size ≥ 3 := by rw [← Array.length_toList, hL]; simp
                omega
              | nil =>
                have ha' : args = #[x0, x1] := Array.toList_inj.mp (by simpa using hL)
                subst ha'; simp at ha0 ha1; subst ha0; subst ha1; rfl
        subst hargsEq
        cases a1 with
        | int idxI =>
          cases hv1 with
          | int bits1 idx =>
            obtain ⟨rfl, hidxPat, _, hidxFits⟩ := hvr1
            have hidxLt : idx < 2 ^ 256 := by
              rw [hidxPat]; unfold Sem.IntTy.pattern
              exact (Int.toNat_lt (Int.emod_nonneg _ (by decide))).mpr (Int.emod_lt_of_pos _ (by decide))
            have hidxEq : idxI = (idx : Int) := by
              simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max,
                decide_eq_true_eq] at hidxFits
              have hlo : (0 : Int) ≤ idxI := by simpa using hidxFits.1
              have hhi : idxI < ((2 ^ 256 : Nat) : Int) := by
                have h2 : idxI ≤ (2 ^ 256 : Int) - 1 := by simpa using hidxFits.2
                omega
              rw [hidxPat]; simp only [Sem.IntTy.pattern]
              rw [Int.emod_eq_of_lt hlo hhi]; omega
            subst hidxEq
            unfold nBytesByteAtOk at hnOk
            cases hb : bodyOf P fid with
            | none => rw [hb] at hnOk; cases hnOk
            | some b =>
              rw [hb] at hnOk; simp only [Bool.and_eq_true, beq_iff_eq] at hnOk
              obtain ⟨⟨⟨hsb, _⟩, hcap0Ok⟩, hblk0⟩ := hnOk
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
                    cases h0 : b.blocks[0]? with
                    | none => rw [h0] at hblk0; cases hblk0
                    | some blk0 =>
                      rw [h0] at hblk0; simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
                      obtain ⟨_, hst⟩ := hblk0
                      split at hst; swap; · cases hst
                      next sid0 vRef sp0 spanN argsSp effsSp sid1 vView plV sid2 vRes sp2 baN argsBa effsBa
                          sid3 acc ro hs0 ht0 =>
                      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Array.isEmpty_iff] at hst
                      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvRefLt, hvViewLt⟩, hvResLt⟩, hvRef0⟩, hvRef1⟩, hvView0⟩, hvView1⟩, hvViewRef⟩,
                          hvResRef⟩, hspanOk⟩, haSp⟩, hplVB⟩, hplVP⟩, hcapV⟩, hbaOk⟩, haBa⟩, hacc⟩, hro⟩ := hst
                      -- Unify `.inl` (existing cell ref) and `.inr` (owned value materialized on entry)
                      have hentUnified :
                          ∃ (e : HeapEntry) (off lenU encSizeU : Nat) (s0 : InterpState) (c0 : Nat) (path0 : List CellStep) (x0 : Value) (base0 : Nat),
                            hv0 = .agg [.ptr e.block off, .int 256 lenU, .int 256 encSizeU] ∧
                            e ∈ G.heap ∧ encSizeU = 32 + ((lenU + 31) / 32) * 32 ∧
                            off + encSizeU ≤ e.len ∧ encSizeU < 2 ^ 256 ∧
                            (∀ j < encSizeU, Written G e.block (off + j)) ∧
                            s0.cells[c0]? = some (some x0) ∧
                            x0.get path0 = .ok (.agg #[.ptr (e.addr + off), .int lenU, .int encSizeU]) ∧
                            CellsKeep s.cells.size s s0 G G ∧
                            StRel G s0 w st ∧
                            EnterOk P (specHost regionLen creations) I fid #[a0, .int idx] effects s w
                              (((frame0 fid b #[] base0).setVal 0 (.ref (.cell c0 path0))).setVal 1 (.int idx)) s0 w := by
                        rcases hvr0 with hsnap | ⟨hnref, hown⟩
                        · cases a0 with
                          | ref ref0 =>
                            cases ref0 with
                            | cell c0 path0 =>
                              obtain ⟨_, x0, v0, hc0, hget0, hds⟩ := hsnap
                              cases v0 with
                              | agg xs0 =>
                                cases hv0 with
                                | agg hs0 =>
                                  obtain ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs0, hhs0, he, rfl, hp, hlenEq, hencEq,
                                      hencForm, hoffEnc, hencLt, hwrit⟩ := hds
                                  subst hxs0; subst hhs0; subst hp; subst hlenEq; subst hencEq
                                  have hentEff := enterSimpleBody2_eff (host := specHost regionLen creations) (I := I)
                                    (v0 := .ref (.cell c0 path0)) (v1 := .int idx) (effects := effects) (s := s) (w := w)
                                    hb hsb hvi0 hti0 htk0
                                  exact ⟨e, off, lenU, encSizeU, s, c0, path0, x0, s.cells.size, rfl, he, hencForm, hoffEnc, hencLt,
                                    hwrit, hc0, hget0, CellsKeep.refl _ _ _, hrel, hentEff⟩
                                | _ => simp [ValRel] at hds
                              | _ => cases hv0 <;> simp [ValRel] at hds
                            | _ => simp [ValRel] at hsnap
                          | _ => simp [ValRel] at hsnap
                        · cases a0 with
                          | agg xs0 =>
                            cases hv0 with
                            | agg hs0 =>
                              obtain ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs0, hhs0, he, rfl, hp, hlenEq, hencEq,
                                  hencForm, hoffEnc, hencLt, hwrit⟩ := hown
                              subst hxs0; subst hhs0; subst hp; subst hlenEq; subst hencEq
                              let s0 : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr (e.addr + off), .int lenU, .int encSizeU])), tys := s.tys.push tgt0 }
                              have hentEff := enterSimpleBody2_eff (host := specHost regionLen creations) (I := I)
                                (v0 := .agg #[.ptr (e.addr + off), .int lenU, .int encSizeU]) (v1 := .int idx)
                                (effects := effects) (s := s) (w := w) hb hsb hvi0 hti0 htk0
                              exact ⟨e, off, lenU, encSizeU, s0, s.cells.size, [],
                                .agg #[.ptr (e.addr + off), .int lenU, .int encSizeU], s.cells.size,
                                rfl, he, hencForm, hoffEnc, hencLt, hwrit, by simp [s0], rfl,
                                cellsKeep_pushCell_some (Nat.le_refl _), stRel_pushCell_fresh hrel, hentEff⟩
                            | _ => simp [ValRel] at hown
                          | _ => cases hv0 <;> simp [ValRel] at hown
                      obtain ⟨e, off, lenU, encSizeU, s0, c0, path0, x0, base0, hhv0, he, hencForm, hoffEnc, hencLt,
                          hwrit, hc0, hget0, hck0, hrel0, hent⟩ := hentUnified
                      subst hhv0
                      have hlenLt : lenU < 2 ^ 256 := by omega
                      have hInSz : e.addr + e.len ≤ w.memory.size := (hrel.heap.inMem e he).2
                      have hMemLt : w.memory.size < 2 ^ 256 := hrel.heap.memLt
                      have hInAddr : e.addr + e.len < 2 ^ 256 := by omega
                      have hoff32Lt : off + 32 < 2 ^ 256 := by omega
                      have haddrLt : e.addr + off < 2 ^ 256 := by omega
                      have haddr32Lt : e.addr + off + 32 < 2 ^ 256 := by omega
                      have hfitU : idx < lenU → off + 32 + idx + 1 ≤ e.len ∧ off + 32 + idx < 2 ^ 256 ∧
                          Written G e.block (off + 32 + idx) := fun hlt => by
                        have h32idx : 32 + idx < encSizeU := by omega
                        refine ⟨by omega, by omega,
                          by simpa [Nat.add_assoc] using hwrit (32 + idx) h32idx⟩
                      have hfitN : idx < lenU → (e.addr + off + 32) + idx < 2 ^ 256 ∧
                          (e.addr + off + 32) + idx + 1 ≤ w.memory.size := fun hlt =>
                        ⟨by omega, by omega⟩
                      have hu := uBytesByteAt_sound huOk hrel0 he hlenLt hidxLt hoff32Lt hfitU hrun
                      have hnf := simpleBody_noFlags hsb
                      have hent0 := simpleBody_entry hsb
                      have hvalLe := simpleBody_valLe hsb
                      let fr0 := ((frame0 fid b #[] base0).setVal 0 (.ref (.cell c0 path0))).setVal 1 (.int idx)
                      have h0sz : fr0.env.size = b.values.size := by simp [fr0, frame0]
                      have hSt : ∀ (k : Nat) st_k, (([⟨sid0, .define vRef (.call sp0 spanN argsSp effsSp)⟩,
                          ⟨sid1, .define vView (.makeView plV .read)⟩,
                          ⟨sid2, .define vRes (.call sp2 baN argsBa effsBa)⟩,
                          ⟨sid3, .«end» acc⟩] : List Fe.IR.Statement)[k]? = some st_k) →
                          blk0.statements[k]? = some st_k := by
                        intro k st_k hk; rw [← Array.getElem?_toList, hs0]; exact hk
                      obtain ⟨heSp, hmaSp⟩ := mapM_args_1_ds (fr := fr0) haSp
                        (by simp [fr0, Frame.setVal, frame0, show 0 < b.values.size by omega]; rfl)
                      subst heSp
                      have hspanBody : (nBodyOf P spanN).isSome = true := by
                        unfold nBytesSpanRefOk at hspanOk; simp only [Bool.and_eq_true] at hspanOk
                        cases hbs : bodyOf P spanN with | none => rw [hbs] at hspanOk; cases hspanOk.2 | some _ => exact bodyOf_nBodyOf_isSome hbs
                      obtain ⟨rtSl, suspSpan, ⟨frSp0, hentSp, hstepsSp⟩, hslideSpan⟩ :=
                        nBytesSpanRef_sound (regionLen := regionLen) (creations := creations) (I := I)
                          (caller := { fr0 with work := [], pending := some ⟨.define vRef, #[]⟩ })
                          (resV := vRef) (c := c0) (path := path0) (x := x0)
                          (addr := e.addr + off) (len := lenU) (enc := encSizeU) (s := s0) (w := w) (rest := rest)
                          hspanOk haddrLt haddr32Lt hc0 hget0 rfl (by simp [fr0, frame0])
                          (by simp [fr0, frame0, hvRefLt]) hnf
                          ⟨blk0, _, by simp [fr0, frame0, hent0, h0], hSt 0 _ rfl⟩
                      have hN0 := steps_call_proj_yield (host := specHost regionLen creations) (I := I)
                        ⟨hnf, by simp [fr0, frame0, hent0, h0], hSt 0 _ rfl, rfl⟩
                        hmaSp hspanBody hentSp hstepsSp
                      let cSl : Nat := s0.cells.size
                      let s1 : InterpState :=
                        { s0 with cells := s0.cells.push (some (.agg #[.ptr (e.addr + off + 32), .int lenU])),
                                  tys := s0.tys.push rtSl.ty }
                      let fr1 : Frame := ({ fr0 with pending := none, sessions := #[(vRef, suspSpan, #[])] }.setVal vRef (.ref (.cell cSl []))).succ
                      have hfr1Eq : ({ { fr0 with work := [], pending := some ⟨.define vRef, #[]⟩ } with
                          pending := none, sessions := ({ fr0 with work := [], pending := some ⟨.define vRef, #[]⟩ }).sessions.push (vRef, suspSpan, #[]) }.setVal vRef (.ref (.cell s0.cells.size []))).succ = fr1 := rfl
                      rw [hfr1Eq] at hN0
                      cases hviRef : b.values[vRef]? with
                      | none => rw [hviRef] at hcapV; cases hcapV
                      | some viRef =>
                        rw [hviRef] at hcapV; dsimp only at hcapV
                        cases htiRef : P.types[viRef.ty]? with
                        | none => rw [htiRef] at hcapV; cases hcapV
                        | some tiRef =>
                          rw [htiRef] at hcapV; dsimp only at hcapV
                          cases htkRef : tiRef.kind with
                          | capability accRef tgtRef =>
                            rw [htkRef] at hcapV; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcapV
                            obtain ⟨htgtEq, hncapTgt⟩ := hcapV
                            have hplVEq : plV = ⟨.capabilityTarget vRef, #[], tgtRef⟩ := by
                              have hb' := placeBase_capTarget_eq hplVB
                              cases plV; dsimp only at hb' hplVP; subst hb'; subst hplVP; exact congrArg (Fe.IR.Place.mk _ _) htgtEq.symm
                            have hN1 := steps_makeView_capTarget (P := P) (host := specHost regionLen creations) (I := I)
                              (fr := fr1) (blk := blk0) (rest := rest) (s := s1) (w := w)
                              (by rw [← hplVEq]; exact ⟨hnf, by simp [fr1, fr0, frame0, hent0, h0], hSt 1 _ rfl, rfl⟩)
                              hviRef htiRef htkRef
                              (by exact succ_setVal_env_self (by simp [fr0, frame0, hvRefLt]))
                              (by simp [fr1, fr0, frame0, hvViewLt])
                            let fr2 := (fr1.setVal vView (.ref (.cell cSl []))).succ
                            obtain ⟨heBa, hmaBa⟩ := mapM_args_2_ds (fr := fr2) haBa
                              (by exact succ_setVal_env_self (by simp [fr1, fr0, frame0, hvViewLt]))
                              (by rw [show fr2.env[1]? = fr1.env[1]? from succ_setVal_env_ne hvView1.symm,
                                      show fr1.env[1]? = fr0.env[1]? from succ_setVal_env_ne hvRef1.symm]; simp [fr0, Frame.setVal, frame0, show 1 < b.values.size by omega]; rfl)
                            subst heBa
                            have hbaBody : (nBodyOf P baN).isSome = true := by
                              unfold nMemSliceByteAtOk at hbaOk
                              cases hbb : bodyOf P baN with | none => rw [hbb] at hbaOk; cases hbaOk | some _ => exact bodyOf_nBodyOf_isSome hbb
                            have hcSl1 : s1.cells[cSl]? = some (some (.agg #[.ptr (e.addr + off + 32), .int lenU])) := by
                              simp [s1, cSl]
                            have hbaS := nMemSliceByteAt_sound (regionLen := regionLen) (creations := creations) (I := I)
                              (rest := { fr2 with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest)
                              hbaOk hcSl1 haddr32Lt hlenLt hidxLt hfitN
                            constructor
                            · intro vals st' ho
                              by_cases hlt : idx < lenU
                              · obtain ⟨stU, hoU, hrelU⟩ := hu.1 hlt
                                rw [hoU] at ho; cases ho
                                have hN2 := steps_call_body_define (host := specHost regionLen creations) (I := I)
                                  ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, h0], hSt 2 _ rfl, rfl⟩
                                  hmaBa hbaBody (by simp [fr2, fr1, fr0, frame0, hvResLt])
                                  (by simp [fr2, fr1]) (hbaS.1 hlt)
                                let fr3 := (fr2.setVal vRes (.int (w.memory.get! ((e.addr + off + 32) + idx)).toNat)).succ
                                have hSt3 : blk0.statements[3]? = some ⟨sid3, .«end» vRef⟩ := by
                                  rw [← hacc]; exact hSt 3 _ rfl
                                have hfr3Stmt : fr3.stmt = 3 := by simp [fr3, fr2, fr1, fr0, frame0]
                                have hfr3St : blk0.statements[fr3.stmt]? = some ⟨sid3, .«end» vRef⟩ := by
                                  rw [hfr3Stmt]; exact hSt3
                                have hfr3Blk : fr3.body.blocks[fr3.block]? = some blk0 := by
                                  simp [fr3, fr2, fr1, fr0, frame0, hent0, h0]
                                have hatEnd : AtStmt fr3 blk0 ⟨sid3, .«end» vRef⟩ :=
                                  ⟨hnf, hfr3Blk, hfr3St, rfl⟩
                                have hN3 := steps_end_session (P := P) (host := specHost regionLen creations) (I := I)
                                  hatEnd rfl
                                  (by rw [← frame_slide_eq fr3]; exact hslideSpan { fr3 with sessions := #[], pending := some ⟨.slide, #[]⟩ } s1 w rest rfl hnf ⟨blk0, _, hfr3Blk, hfr3St⟩)
                                let fr4 := { fr3 with sessions := #[], pending := none, work := [] }.succ
                                have hretVal : AtReturn fr4 (.int (w.memory.get! ((e.addr + off + 32) + idx)).toNat) :=
                                  atReturn_some_ds hnf (by simp [fr4, fr3, fr2, fr1, fr0, frame0, hent0, h0])
                                    (by rw [← Array.getElem?_toList, hs0]; rfl) ht0 rfl
                                    (by simp [fr4]) (by simp [fr4, fr3, fr2, fr1, fr0, frame0])
                                    (by rw [hro, show fr4.env = fr3.env from succ_clear_env fr3]; exact succ_setVal_env_self (by simp [fr2, fr1, fr0, frame0, hvResLt]))
                                have haddrEq : (e.addr + off + 32) + idx = e.addr + (off + 32 + idx) := by omega
                                rw [haddrEq] at hretVal
                                have hbyteLt : (w.memory.get! (e.addr + (off + 32 + idx))).toNat < 256 := UInt8.toNat_lt _
                                refine ⟨G, .int (w.memory.get! (e.addr + (off + 32 + idx))).toNat, s1, w,
                                  W.le_refl G, by omega,
                                  cellsKeep_trans_sameG hck0 (cellsKeep_pushCell_some hck0.1),
                                  ⟨fr0, s0, w, fr4, hent, hN0.trans (hN1.trans (hN2.trans hN3)), hretVal⟩,
                                  ?_, stRel_pushCell_fresh hrelU⟩
                                simp only [List.head?_cons, ValRel,
                                  Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, ↓reduceIte,
                                  decide_eq_true_eq]
                                refine ⟨trivial, ?_, by decide, by omega, by omega⟩
                                simp only [Sem.IntTy.pattern]
                                have : ((w.memory.get! (e.addr + (off + 32 + idx))).toNat : Int) % ((2 ^ 8 : Nat) : Int) =
                                    ((w.memory.get! (e.addr + (off + 32 + idx))).toNat : Int) :=
                                  Int.emod_eq_of_lt (by omega) (by omega)
                                rw [this]; rfl
                              · have hoH := hu.2 (Nat.le_of_not_lt hlt)
                                rw [hoH] at ho; cases ho
                            · intro out ho _
                              by_cases hlt : idx < lenU
                              · obtain ⟨_, hoU, _⟩ := hu.1 hlt
                                rw [hoU] at ho; cases ho
                              · have hge : lenU ≤ idx := Nat.le_of_not_lt hlt
                                have hoH := hu.2 hge
                                rw [hoH] at ho; cases ho
                                obtain ⟨mE, sE, wE, hstE, hexitE⟩ := steps_call_body_exit (host := specHost regionLen creations) (I := I)
                                  ⟨hnf, by simp [fr2, fr1, fr0, frame0, hent0, h0], hSt 2 _ rfl, rfl⟩
                                  hmaBa hbaBody (hbaS.2 hge)
                                exact ⟨.panic 50, .inr ⟨fr0, s0, w, mE, sE, wE, hent, hN0.trans (hN1.trans hstE), hexitE⟩,
                                  ⟨.revert (Fe.EVM.panicData 50), rfl, .panic 50⟩⟩
                          | _ => rw [htkRef] at hcapV; cases hcapV
                  | _ => rw [htk0] at hcap0Ok; cases hcap0Ok
          | _ => simp [ValRel] at hvr1
        | _ => cases hv1 <;> simp [ValRel] at hvr1

end Fe.Link2.BytesByteAt
