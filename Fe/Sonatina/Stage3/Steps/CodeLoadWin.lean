import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Cfg.AdceHEvm

/-!
# The window `evm_code_load` becomes, and what running it does (`s3/s7c`)

Sonatina's `emit_const_load_from_addr` (`crates/codegen/src/transform/evm/const_data.rs`) replaces
`vD.i256 = evm_code_load off` by

    vP.*i256 = alloca i256;
    evm_code_copy vP off 32.i256;
    vD.i256 = mload vP i256;

`win vP off vD` is that list, `cl vD off` the statement it replaces.  `window_run`: a run of the
window (and what follows) is a run of what follows, in the environment with `vP` bound to the scratch
block and `vD` to the word of the running code at `off`, in the state with the block allocated and
written; that word is what `evm_code_load off` gives.

The one place the two differ: H's `codeLoad` reads the code at `st.uword v` (the word modulo
`2 ^ 256`), `evm_code_copy` at `st.word v`.  They agree for an offset below `2 ^ 256`, which `WordLt`
says of the offset's value; the check asks it of immediates (`immOk`) and of every integer a
declaration binds (`WB`, from `tyWB` of the declared types).
-/

namespace Fe.Sonatina.Stage3.Place.CodeLoad

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a

/-! ## The statements -/

/-- The window for the offset `off`: scratch block `vP`, result `vD`. -/
def win (vP : Nat) (off : Operand) (vD : Nat) : List HStmt :=
  [⟨[(vP, .ptr (.int 256))], .base (.alloca (.int 256))⟩,
   ⟨[], .base (.evm .codeCopy [.var vP, off, .imm 256 32])⟩,
   ⟨[(vD, .int 256)], .base (.mload (.var vP) (.int 256))⟩]

/-- The statement the window replaces. -/
def cl (vD : Nat) (off : Operand) : HStmt := ⟨[(vD, .int 256)], .base (.evm .codeLoad [off])⟩

/-! ## What the code reads -/

/-- The word of the running code at offset `n`: `evm_code_load`'s result, and the 32 bytes
    `evm_code_copy` writes. -/
def codeWord (I : ExecutionEnv) (n : Nat) : Nat :=
  (uInt256OfByteArray (I.code.readWithPadding n 32)).toNat

theorem codeWord_lt (I : ExecutionEnv) (n : Nat) : codeWord I n < 2 ^ 256 :=
  AdceH.uint256_toNat_lt _

theorem evmH_codeLoad (I : ExecutionEnv) (st : H.State) (x : H.Val) :
    H.evmH I st .codeLoad [x] = .ok [.int 256 (codeWord I (st.word x % 2 ^ 256))] st := by
  have hmf : (EvmOp.codeLoad).memFree = true := rfl
  unfold H.evmH
  simp [EvmOp.arity, hmf, H.liftFe, EvmOp.run, Fe.EVM.cload, Fe.Sonatina.word, H.ofSonatina,
    H.State.uword, codeWord]
  rfl

section run

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

theorem stepInst_codeLoad (e : HEnv) (st : H.State) {off : Operand} {x : H.Val}
    (hx : H.evalOp e off = some x) (hs : x.isScalar = true) :
    H.stepInst c I e st (.base (.evm .codeLoad [off])) =
      .ok [.int 256 (codeWord I (st.word x % 2 ^ 256))] st := by
  simp [H.stepInst, hx, hs, evmH_codeLoad]

theorem stepInst_codeCopy (e : HEnv) (st : H.State) {vP b : Nat} {off : Operand}
    (he : e[vP]? = some (.ptr b 0)) (hr : st.range (.ptr b 0) 32 = some (.at b 0)) :
    (∃ v, H.evalOp e off = some v ∧ v.isScalar = true ∧
        H.stepInst c I e st (.base (.evm .codeCopy [.var vP, off, .imm 256 32])) =
          .ok [] (st.writeBytes (.at b 0) (I.code.readWithPadding (st.word v) 32))) ∨
      stuckI (H.stepInst c I e st (.base (.evm .codeCopy [.var vP, off, .imm 256 32]))) = true := by
  have himm : H.evalOp e (.imm 256 32) = some (.int 256 32) := rfl
  have hp : (H.Val.ptr b 0).isScalar = true := rfl
  have hi : (H.Val.int 256 32).isScalar = true := rfl
  rcases hw : H.evalOp e off with _ | v
  · exact .inr (by simp [H.stepInst, List.mapM_cons, evalOp_var', he, hw, stuckI])
  · by_cases hs : v.isScalar = true
    · exact .inl ⟨v, rfl, hs, by
        simp [H.stepInst, List.mapM_cons, evalOp_var', himm, he, hw, hs, H.evmH, EvmOp.arity,
          EvmOp.memFree, H.State.word, H.Val.word, hr, List.all_cons, hp, hi]⟩
    · exact .inr (by
        simp only [Bool.not_eq_true] at hs
        simp [H.stepInst, List.mapM_cons, evalOp_var', himm, he, hw, hs, stuckI, List.all_cons, hp, hi])

theorem exec_codeCopy {e : HEnv} {vP b : Nat} {blk : H.MemBlock} {off : Operand} {rest : List HStmt}
    {st : H.State} {o' : BOut H.Val H.State H.Outcome} (he : e[vP]? = some (.ptr b 0))
    (hb : st.blocks[b]? = some blk) (hsz : blk.size = 32)
    (h : ExecBodyO (HLang c I) C e
      (⟨[], .base (.evm .codeCopy [.var vP, off, .imm 256 32])⟩ :: rest) st o') :
    ∃ v, H.evalOp e off = some v ∧ v.isScalar = true ∧
      ExecBodyO (HLang c I) C e rest
        (st.writeBytes (.at b 0) (I.code.readWithPadding (st.word v) 32)) o' := by
  have hr : st.range (.ptr b 0) 32 = some (.at b 0) :=
    Fe.Sonatina.Stage3.Place.S11a.range_ptr hb hsz (by decide) (by omega) (by omega)
  rcases stepInst_codeCopy (c := c) (I := I) e st (off := off) he hr with
    ⟨v, hw, hs, hstep⟩ | hstuck
  · obtain ⟨vals, st₂, e₁, hi, hbd, hrest⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
      (by simp) (.inl ⟨_, _, hstep⟩) h
    have hi' := hstep.symm.trans hi
    simp only [IRes.ok.injEq] at hi'
    obtain ⟨rfl, rfl⟩ := hi'
    have hbd' : H.bindVals c.structs e [] [] = some e₁ := hbd
    rw [bindVals_nil] at hbd'
    cases hbd'
    exact ⟨v, hw, hs, hrest⟩
  · obtain ⟨vals, st₂, e₁, hi, -, -⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
      (by simp) (.inr hstuck) h
    have : stuckI (H.stepInst c I e st
        (.base (.evm .codeCopy [.var vP, off, .imm 256 32]))) = true := hstuck
    rw [show H.stepInst c I e st (.base (.evm .codeCopy [.var vP, off, .imm 256 32])) = _ from hi]
      at this
    simp [stuckI] at this

theorem stepInst_mload (e : HEnv) (st : H.State) {vP b w : Nat} (he : e[vP]? = some (.ptr b 0))
    (hr : st.range (.ptr b 0) 32 = some (.at b 0)) (hl : st.load b 0 (.int 256) = some (.int 256 w)) :
    H.stepInst c I e st (.base (.mload (.var vP) (.int 256))) = .ok [.int 256 w] st := by
  have hv : H.Ty.value (.int 256) = true := by decide
  simp [H.stepInst, evalOp_var', he, hv, hr, hl, H.Val.isScalar]

theorem exec_mload {e : HEnv} {vP vD b w : Nat} {rest : List HStmt} {st : H.State}
    {o' : BOut H.Val H.State H.Outcome} (he : e[vP]? = some (.ptr b 0))
    (hr : st.range (.ptr b 0) 32 = some (.at b 0)) (hl : st.load b 0 (.int 256) = some (.int 256 w))
    (hw : w < 2 ^ 256)
    (h : ExecBodyO (HLang c I) C e
      (⟨[(vD, .int 256)], .base (.mload (.var vP) (.int 256))⟩ :: rest) st o') :
    ExecBodyO (HLang c I) C (e.insert vD (.int 256 w)) rest st o' := by
  obtain ⟨vals, st₂, e₁, hi, hb, hrest⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
    (by simp) (.inl ⟨_, _, stepInst_mload e st he hr hl⟩) h
  have hi' := (stepInst_mload (c := c) (I := I) e st he hr hl).symm.trans hi
  simp only [IRes.ok.injEq] at hi'
  obtain ⟨rfl, rfl⟩ := hi'
  have hb' : H.bindVals c.structs e [(vD, .int 256)] [.int 256 w] = some e₁ := hb
  rw [bindVals_single _ _ _ _ _ (by simpa [H.Val.fits] using hw)] at hb'
  cases hb'
  exact hrest

end run

/-! ## The scratch block -/

/-- The state after the window's `alloca` (32 bytes at address word `addr`, holding `fresh`) and
    `evm_code_copy` of `bs`. -/
def scratchSt (st : H.State) (addr : Nat) (fresh : List UInt8) (bs : ByteArray) : H.State :=
  (st.alloc .alloca 32 addr fresh).writeBytes (.at st.blocks.size 0) bs

theorem scratch_size (st : H.State) (addr : Nat) (fresh : List UInt8) (bs : ByteArray) :
    (scratchSt st addr fresh bs).blocks.size = st.blocks.size + 1 := by
  simp [scratchSt, H.State.writeBytes, write_blocks_size, H.State.alloc]

theorem scratch_blk (st : H.State) (addr : Nat) (fresh : List UInt8) (bs : ByteArray) :
    ∃ blk : H.MemBlock, (scratchSt st addr fresh bs).blocks[st.blocks.size]? = some blk ∧
      blk.size = 32 := by
  simp only [scratchSt, H.State.writeBytes, write_blocks_get?, alloc_get?, if_true]
  exact ⟨_, rfl, rfl⟩

theorem scratch_range (st : H.State) (addr : Nat) (fresh : List UInt8) (bs : ByteArray) :
    (scratchSt st addr fresh bs).range (.ptr st.blocks.size 0) 32 = some (.at st.blocks.size 0) := by
  obtain ⟨blk, hb, hsz⟩ := scratch_blk st addr fresh bs
  exact Fe.Sonatina.Stage3.Place.S11a.range_ptr hb hsz (by decide) (by omega) (by omega)

theorem scratch_cells (st : H.State) (addr : Nat) (fresh : List UInt8) (hf : fresh.length = 32)
    (bs : ByteArray) (hbs : bs.size = 32) :
    (scratchSt st addr fresh bs).cellsAt st.blocks.size 0 32 = bs.toList.map MByte.byte := by
  have hlt : st.blocks.size < (scratchSt st addr fresh bs).blocks.size := by
    rw [scratch_size]; omega
  rw [cellsAt_eq hlt]
  apply List.ext_getElem
  · simp [toList_length, hbs]
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range]
    have hb : st.blocks.size < (st.alloc .alloca 32 addr fresh).blocks.size := by
      simp [H.State.alloc]
    have hsz : 0 + (bs.toList.map MByte.byte).length ≤
        (st.alloc .alloca 32 addr fresh).blocks[st.blocks.size].bytes.size := by
      simp [H.State.alloc, toList_length, hbs, hf]
    have hcw := cell_write (st.alloc .alloca 32 addr fresh) st.blocks.size 0
      (bs.toList.map MByte.byte) st.blocks.size i hb hsz
    have hi : i < (bs.toList.map MByte.byte).length := by
      simpa [toList_length, hbs] using h1
    simp only [scratchSt, H.State.writeBytes, Nat.zero_add, Nat.zero_le, and_self, if_true,
      Nat.sub_zero] at hcw ⊢
    rw [hcw, List.getElem?_eq_getElem hi]
    rfl

theorem scratch_load (st : H.State) (addr : Nat) (fresh : List UInt8) (hf : fresh.length = 32)
    (bs : ByteArray) (hbs : bs.size = 32) :
    (scratchSt st addr fresh bs).load st.blocks.size 0 (.int 256) =
      some (.int 256 (uInt256OfByteArray bs).toNat) := by
  have hfr : fragsOf (bs.toList.map MByte.byte) = none := by
    rcases bs.toList with _ | ⟨x, l⟩ <;> simp [fragsOf]
  have hm : (bs.toList.map MByte.byte).mapM
      (fun c : MByte => c.val? (scratchSt st addr fresh bs).addrOf) = some bs.toList := by
    have := mapM_val?_map (scratchSt st addr fresh bs).addrOf MByte.byte id (fun _ => rfl) bs.toList
    simpa using this
  unfold H.State.load
  simp only [scratch_cells st addr fresh hf bs hbs, hm, hfr]
  rw [if_pos (AdceH.uint256_toNat_lt _)]
  have : (⟨bs.toList.toArray⟩ : ByteArray) = bs := by
    apply ByteArray.ext
    simp [Reasoning.Theory.byteArray_toList_eq]
  rw [this]

/-! ## Running the window -/

section run'

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

/-- A run of the window and what follows: the offset evaluates, and the run goes on from `rest`, in
    the environment with the scratch block's pointer and the code's word at the offset (the digest
    `vD`), in the state with the block allocated and written.  The window never halts. -/
theorem window_run {e : HEnv} {vP vD : Nat} {off : Operand} {rest : List HStmt} {st : H.State}
    {o' : BOut H.Val H.State H.Outcome} (hoff : vP ∉ off.ids)
    (h : ExecBodyO (HLang c I) C e (win vP off vD ++ rest) st o') :
    ∃ (v : H.Val) (addr : Nat) (fresh : List UInt8), H.evalOp e off = some v ∧
      v.isScalar = true ∧ fresh.length = 32 ∧ H.AddrOk addr 32 ∧
      ExecBodyO (HLang c I) C
        ((e.insert vP (.ptr st.blocks.size 0)).insert vD
          (.int 256 (codeWord I ((st.alloc .alloca 32 addr fresh).word v))))
        rest (scratchSt st addr fresh
          (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32)) o' := by
  simp only [win, List.cons_append, List.nil_append] at h
  obtain ⟨n, addr, fresh, hn, ha, hf, h⟩ := exec_alloca h
  have hn32 : n = 32 := by
    have : H.sizeOf c.structs H.sizeFuel (.int 256) = some 32 := by
      simp [H.sizeOf, H.sizeFuel]
    rw [this] at hn
    exact (Option.some.inj hn).symm
  subst hn32
  have hb : (st.alloc .alloca 32 addr fresh).blocks[st.blocks.size]? =
      some ⟨32, (fresh.map MByte.byte).toArray, addr, .alloca⟩ := by
    simp [alloc_get?]
  have hbsz : (⟨32, (fresh.map MByte.byte).toArray, addr, .alloca⟩ : H.MemBlock).size = 32 := rfl
  obtain ⟨v, hv, hs, h⟩ := exec_codeCopy (by simp) hb hbsz h
  refine ⟨v, addr, fresh, ?_, hs, hf, ha, ?_⟩
  · rw [← hv]
    cases off with
    | var x =>
      have hx : x ≠ vP := fun hh => hoff (by simp [Operand.ids, hh])
      simp [H.evalOp, insert_get, hx.symm]
    | imm b n => rfl
  · have hbs : (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32).size = 32 :=
      Fe.Sonatina.Check.readWithPadding_size' _ _ _
    have hr := scratch_range st addr fresh (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32)
    have hl := scratch_load st addr fresh hf (I.code.readWithPadding ((st.alloc .alloca 32 addr fresh).word v) 32) hbs
    exact exec_mload (by simp) hr hl (AdceH.uint256_toNat_lt _) h

end run'

/-! ## Offsets below `2 ^ 256` -/

/-- An integer value below `2 ^ 256`; a pointer's word is below it by H's definition. -/
def WordLt (v : H.Val) : Prop := ∀ bits n, v = .int bits n → n < 2 ^ 256

/-- Every integer in the environment is below `2 ^ 256`. -/
abbrev WB (e : HEnv) : Prop := ∀ (k : Nat) (v : H.Val), e[k]? = some v → WordLt v

/-- An immediate offset below `2 ^ 256`; a variable's value is `WB`'s. -/
def immOk : Operand → Bool
  | .imm _ c => decide (c < 2 ^ 256)
  | .var _ => true

/-- A declared type that holds no integer above 256 bits. -/
def tyWB : Ty → Bool
  | .int k => decide (k ≤ 256)
  | _ => true

theorem WordLt.word_lt {v : H.Val} (h : WordLt v) (addr : Nat → Nat) : v.word addr < 2 ^ 256 := by
  cases v with
  | int bits n => exact h bits n rfl
  | ptr b o => exact Nat.mod_lt _ (by positivity)
  | agg fs => exact by positivity
  | cref _ g p => exact by positivity

theorem WordLt.ptr (b o : Nat) : WordLt (.ptr b o) := fun _ _ h => by cases h

theorem WordLt.int256 {n : Nat} (h : n < 2 ^ 256) : WordLt (.int 256 n) := fun bits m hv => by
  simp only [H.Val.int.injEq] at hv
  obtain ⟨-, rfl⟩ := hv
  exact h

theorem WB.empty : WB {} := fun k v h => by simp at h

theorem WB.insert {e : HEnv} (he : WB e) {d : Nat} {v : H.Val} (hv : WordLt v) :
    WB (e.insert d v) := fun k w hk => by
  rw [insert_get] at hk
  by_cases hdk : d = k
  · rw [if_pos hdk] at hk
    cases hk
    exact hv
  · rw [if_neg hdk] at hk
    exact he k w hk

theorem fitsIn_wordLt {structs : List (String × List Ty)} {ty : Ty} {v : H.Val}
    (ht : tyWB ty = true) (hf : v.fitsIn structs ty = true) : WordLt v := by
  intro bits n hv
  subst hv
  cases ty with
  | int k =>
    simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    simp only [tyWB, decide_eq_true_eq] at ht
    exact lt_of_lt_of_le hf.2 (Nat.pow_le_pow_right (by decide) ht)
  | ptr q =>
    simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    exact hf.2
  | objRef q =>
    simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    exact hf.2
  | struct _ => simp [H.Val.fitsIn] at hf
  | array _ _ => simp [H.Val.fitsIn] at hf
  | unit => simp [H.Val.fitsIn] at hf
  | constRef _ => simp [H.Val.fitsIn] at hf
  | enum _ => simp [H.Val.fitsIn] at hf

theorem WB.foldl {structs : List (String × List Ty)} :
    ∀ (l : List ((Nat × Ty) × H.Val)) {e : HEnv}, WB e →
      (∀ p ∈ l, tyWB p.1.2 = true ∧ p.2.fitsIn structs p.1.2 = true) →
      WB (l.foldl (fun env (d, v) => env.insert d.1 v) e)
  | [], _, he, _ => he
  | (d, v) :: l, _, he, hl => by
    simp only [List.foldl_cons]
    exact WB.foldl l (he.insert (fitsIn_wordLt (hl _ (List.mem_cons_self ..)).1
      (hl _ (List.mem_cons_self ..)).2)) (fun p hp => hl p (List.mem_cons_of_mem _ hp))

/-- Binding values that fit declarations without integers above 256 bits keeps every integer below
    `2 ^ 256`. -/
theorem WB.bindVals {structs : List (String × List Ty)} {e e₁ : HEnv} (he : WB e)
    {ds : List (Nat × Ty)} {vs : List H.Val} (hds : ∀ d ∈ ds, tyWB d.2 = true)
    (h : H.bindVals structs e ds vs = some e₁) : WB e₁ := by
  unfold H.bindVals at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    exact WB.foldl _ he fun p hp => ⟨hds _ (List.of_mem_zip hp).1, hc.2 p hp⟩
  · cases h

theorem WB.evalOp {e : HEnv} (he : WB e) {off : Operand} (hi : immOk off = true) {v : H.Val}
    (h : H.evalOp e off = some v) : WordLt v := by
  cases off with
  | var x => exact he x v h
  | imm b c =>
    simp only [H.evalOp, Option.some.injEq] at h
    subst h
    intro bits n hv
    simp only [H.Val.int.injEq] at hv
    obtain ⟨-, rfl⟩ := hv
    simpa [immOk] using hi

/-! ## The window and the statement -/

theorem renOp_id (o : Operand) : renOp id o = o := by cases o <;> rfl

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

/-- A run of the output's window is matched by the input's `evm_code_load`: the offset evaluates to
    related values in both, below `2 ^ 256` (`WB`, `immOk`), so `evm_code_copy`'s word is
    `evm_code_load`'s, and the states stay related at the same world (the scratch block is outside
    the injection). -/
theorem codeLoadWin_sim {C' : CallRel (HLang c I)} {f : HFunc} {ρ : Inj} {vP vD : Nat}
    {off : Operand} {e' e : HEnv} {st' st : H.State} {rest' : List HStmt}
    {bo' : BOut H.Val H.State H.Outcome} (hoff : immOk off = true) (hk : ∀ x ∈ off.ids, x ∈ f.ids)
    (hP : vP ∉ f.ids) (hwb : WB e') (hE : EnvM f.ids id ρ e' e) (hS : StRel ρ st' st)
    (h : ExecBodyO (HLang c I) C' e' (win vP off vD ++ rest') st' bo') :
    ∃ (e₁' : HEnv) (st₁' : H.State) (x : Nat),
      HStep c I e st (cl vD off) (.ok [.int 256 x] st) ∧ x < 2 ^ 256 ∧
      EnvM f.ids id ρ e₁' (e.insert vD (.int 256 x)) ∧ StRel ρ st₁' st ∧ WB e₁' ∧
      ExecBodyO (HLang c I) C' e₁' rest' st₁' bo' := by
  have hvP : vP ∉ off.ids := fun hm => hP (hk _ hm)
  obtain ⟨v', addr, fresh, hv', hsc, hf, ha, hrun⟩ := window_run hvP h
  have hpull : H.evalOp (pullEnv f.ids id e') off = some v' := by
    rw [evalOp_pull hk, renOp_id]
    exact hv'
  obtain ⟨y, hy, hrel⟩ := evalOp_rel hE.pull hpull
  have hS1 := hS.alloc_left .alloca 32 addr fresh
  have hword : (st'.alloc .alloca 32 addr fresh).word v' = st.word y := hrel.word_eq hS1
  have hlt : st.word y < 2 ^ 256 := hword ▸ (hwb.evalOp hoff hv').word_lt _
  have hysc : y.isScalar = true := by rw [← hrel.isScalar_eq]; exact hsc
  rw [hword] at hrun
  refine ⟨_, _, codeWord I (st.word y), HStep.ok ?_, codeWord_lt _ _, ?_,
    hS.alloc_write_left .alloca 32 addr 0 fresh _, ?_, hrun⟩
  · show H.stepInst c I e st (.base (.evm .codeLoad [off])) = _
    rw [stepInst_codeLoad e st hy hysc, Nat.mod_eq_of_lt hlt]
  · intro k hkf v'' hv
    have hv : ((e'.insert vP (.ptr st'.blocks.size 0)).insert vD
        (.int 256 (codeWord I (st.word y))))[k]? = some v'' := hv
    by_cases hdk : vD = k
    · rw [insert_get, if_pos hdk] at hv
      cases hv
      exact ⟨.int 256 (codeWord I (st.word y)), by rw [insert_get, if_pos hdk], .int⟩
    · have hpk : vP ≠ k := fun hh => hP (hh ▸ hkf)
      rw [insert_get, if_neg hdk, insert_get, if_neg hpk] at hv
      obtain ⟨v, hv₁, hr⟩ := hE k hkf v'' hv
      exact ⟨v, by rw [insert_get, if_neg hdk]; exact hv₁, hr⟩
  · exact (hwb.insert (WordLt.ptr _ _)).insert (WordLt.int256 (codeWord_lt _ _))

end sim

end Fe.Sonatina.Stage3.Place.CodeLoad
