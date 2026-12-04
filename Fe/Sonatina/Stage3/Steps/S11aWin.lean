import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.H.MemoryFacts

/-!
# The window `keccak_words` writes, and what running it does (`s3/s11a`)

`evm_keccak256_words w₀ … w(k-1)` becomes (`crates/codegen/src/transform/evm/keccak_words.rs`)

    vP.*[i256; k] = alloca [i256; k];
    vB.i256 = ptr_to_int vP i256;
    mstore vB w₀ i256;
    vA₁.i256 = add vB 32.i256;  mstore vA₁ w₁ i256;  …
    vD.i256 = evm_keccak256 vB (32 k).i256;

`winStmts` is that list; `winOk` reads its ids off the output's statements and checks the head of
a block's remaining statements is exactly it.

`window_run`: a run of the window (and what follows) in any environment and state is a run of what
follows, in the environment with `vD` bound to the digest and the state after the scratch block's
allocation and stores (`winSt`), once the words evaluate.  The window never halts: its accesses
are inside the block the `alloca` made (`AddrOk addr (k * 32)`).  `winSt_bytes`: the bytes
`evm_keccak256` reads are the words' 32-byte encodings in order, those of `Interp.keccakOfWords`.
-/

namespace Fe.Sonatina.Stage3.Place.S11a

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The statements -/

/-- The stores of the words `ws` from index `i`: `vA = add vB (32 i)`, then `mstore vA w`. -/
def storeStmts (vB : Nat) : Nat → List Operand → List Nat → List HStmt
  | i, w :: ws, vA :: vAs =>
    ⟨[(vA, .int 256)], .base (.bin .add (.var vB) (.imm 256 (32 * i)))⟩ ::
      ⟨[], .base (.mstore (.var vA) w (.int 256))⟩ :: storeStmts vB (i + 1) ws vAs
  | _, _, _ => []

/-- The window for the words `ws` (not empty): scratch block `vP`, its address `vB`, the other
    stores' addresses `vAs`, the digest `vD`. -/
def winStmts (ws : List Operand) (vP vB : Nat) (vAs : List Nat) (vD : Nat) : List HStmt :=
  match ws with
  | [] => []
  | w₀ :: ws' =>
    ⟨[(vP, .ptr (.array (.int 256) ws.length))], .base (.alloca (.array (.int 256) ws.length))⟩ ::
    ⟨[(vB, .int 256)], .base (.cast .ptrToInt (.var vP) (.int 256))⟩ ::
    ⟨[], .base (.mstore (.var vB) w₀ (.int 256))⟩ :: (storeStmts vB 1 ws' vAs ++
      [⟨[(vD, .int 256)], .base (.evm .keccak256 [.var vB, .imm 256 (32 * ws.length)])⟩])

/-- The id a statement defines (0 if none). -/
def dstOf (s : HStmt) : Nat := (s.dsts.headD (0, .unit)).1

/-- The ids of the window at the head of `body`, read off it: if the first `2 k + 2` statements
    are the window for `ws` with them, the ids and the statements that follow. -/
def winOk (ws : List Operand) (body : List HStmt) :
    Option (Nat × Nat × List Nat × Nat × List HStmt) :=
  let n := ws.length
  let vP := dstOf (body.getD 0 default)
  let vB := dstOf (body.getD 1 default)
  let vAs := (List.range (n - 1)).map fun j => dstOf (body.getD (3 + 2 * j) default)
  let vD := dstOf (body.getD (2 * n + 1) default)
  if n ≠ 0 ∧ body.take (2 * n + 2) = winStmts ws vP vB vAs vD then
    some (vP, vB, vAs, vD, body.drop (2 * n + 2))
  else none

theorem winOk_spec {ws body vP vB vAs vD rest}
    (h : winOk ws body = some (vP, vB, vAs, vD, rest)) :
    ws ≠ [] ∧ vAs.length + 1 = ws.length ∧ body = winStmts ws vP vB vAs vD ++ rest := by
  simp only [winOk] at h
  split at h
  · rename_i hc
    cases h
    refine ⟨fun h => hc.1 (by rw [h]; rfl), ?_, ?_⟩
    · simp only [List.length_map, List.length_range]
      have : ws.length ≠ 0 := hc.1
      omega
    · rw [← hc.2]
      exact (List.take_append_drop _ _).symm
  · cases h

/-! ## Running the statements -/

/-- Binding one value that fits. -/
theorem bindVals_single (structs : List (String × List Ty)) (e : HEnv) (d : Nat) (ty : Ty)
    (v : H.Val) (hf : v.fits ty = true) :
    H.bindVals structs e [(d, ty)] [v] = some (e.insert d v) := by
  simp [H.bindVals, H.Val.fitsIn_of_fits hf]

theorem bindVals_nil (structs : List (String × List Ty)) (e : HEnv) :
    H.bindVals structs e [] [] = some e := by simp [H.bindVals]

section run

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

theorem evalOp_var' (e : HEnv) (x : Nat) : H.evalOp e (.var x) = e[x]? := rfl

theorem execBody_cons_aux {e : (HLang c I).Env} {l : List HStmt} {st : (HLang c I).St}
    {o : (HLang c I).BO} (h : ExecBodyO (HLang c I) C e l st o) :
    ∀ (s : HStmt) (rest : List HStmt), l = s :: rest → (∀ g as, s.inst ≠ .base (.call g as)) →
    (∃ vs st₁ e₁, HStep c I e st s (.ok vs st₁) ∧ H.bindVals c.structs e s.dsts vs = some e₁ ∧
        ExecBodyO (HLang c I) C e₁ rest st₁ o) ∨
      (∃ x, HStep c I e st s (.halt x) ∧ o = .halt x) := by
  intro s rest hl hnc
  cases h with
  | nil => cases hl
  | step hs hb hr =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    exact .inl ⟨_, _, _, hs, hb, hr⟩
  | halt hs =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    exact .inr ⟨_, hs, rfl⟩
  | call hs _ _ _ _ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    exact absurd (hSyn_call.mp hs) (hnc _ _)
  | callHalt hs _ _ =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    exact absurd (hSyn_call.mp hs) (hnc _ _)

theorem execBody_cons {e : HEnv} {s : HStmt} {rest : List HStmt} {st : H.State}
    {o : BOut H.Val H.State H.Outcome} (hnc : ∀ g as, s.inst ≠ .base (.call g as))
    (h : ExecBodyO (HLang c I) C e (s :: rest) st o) :
    (∃ vs st₁ e₁, HStep c I e st s (.ok vs st₁) ∧ H.bindVals c.structs e s.dsts vs = some e₁ ∧
        ExecBodyO (HLang c I) C e₁ rest st₁ o) ∨
      (∃ x, HStep c I e st s (.halt x) ∧ o = .halt x) :=
  execBody_cons_aux h s rest rfl hnc

/-- A statement that is no allocation and no call, whose `stepInst` is `ok` or stuck, steps only
    to what `stepInst` gives, and does not halt. -/
theorem exec_stmt_ok {e : HEnv} {st : H.State} {s : HStmt} {rest : List HStmt}
    {o : BOut H.Val H.State H.Outcome}
    (hnc : ∀ g as, s.inst ≠ .base (.call g as))
    (hna : ∀ ty, s.inst ≠ .base (.alloca ty)) (hnm : ∀ a, s.inst ≠ .base (.malloc a))
    (hcl : (∃ vals st₁, H.stepInst c I e st s.inst = .ok vals st₁) ∨
      stuckI (H.stepInst c I e st s.inst) = true)
    (h : ExecBodyO (HLang c I) C e (s :: rest) st o)
    (hno : ∀ ty, s.inst ≠ .objAlloc ty := by simp) :
    ∃ vals st₁ e₁, H.stepInst c I e st s.inst = .ok vals st₁ ∧
      H.bindVals c.structs e s.dsts vals = some e₁ ∧ ExecBodyO (HLang c I) C e₁ rest st₁ o := by
  have key : ∀ r, HStep c I e st s r →
      ∃ vals st₁, H.stepInst c I e st s.inst = .ok vals st₁ ∧ r = .ok vals st₁ := by
    intro r hr
    cases hr with
    | ok hi => exact ⟨_, _, hi, rfl⟩
    | exit hi =>
      rcases hcl with ⟨_, _, h⟩ | h <;> rw [hi] at h
      · cases h
      · simp [stuckI] at h
    | ub hi =>
      rcases hcl with ⟨_, _, h⟩ | h <;> rw [hi] at h
      · cases h
      · simp [stuckI] at h
    | alloca hs => exact absurd hs (hna _)
    | objAlloc hs => exact absurd hs (hno _)
    | malloc hs => exact absurd hs (hnm _)
    | exhausted hs => exact absurd hs (hnm _)
  rcases execBody_cons hnc h with ⟨vs, st₁, e₁, hs, hb, hr⟩ | ⟨x, hs, rfl⟩
  · obtain ⟨vals, st₂, hi, hr'⟩ := key _ hs
    cases hr'
    exact ⟨_, _, _, hi, hb, hr⟩
  · obtain ⟨vals, st₂, hi, hr'⟩ := key _ hs
    cases hr'

theorem exec_alloca {e : HEnv} {vP : Nat} {ty q : Ty} {rest : List HStmt} {st : H.State}
    {o : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C e (⟨[(vP, .ptr q)], .base (.alloca ty)⟩ :: rest) st o) :
    ∃ n addr fresh, H.sizeOf c.structs H.sizeFuel ty = some n ∧ H.AddrOk addr n ∧
      fresh.length = n ∧
      ExecBodyO (HLang c I) C (e.insert vP (.ptr st.blocks.size 0)) rest
        (st.alloc .alloca n addr fresh) o := by
  rcases execBody_cons (by simp) h with ⟨vs, st₁, e₁, hs, hb, hr⟩ | ⟨x, hs, rfl⟩
  · cases hs with
    | ok hi => simp [H.stepInst] at hi
    | alloca hs' hn ha hf =>
      simp only [HInst.base.injEq, Inst.alloca.injEq] at hs'
      subst hs'
      have hb' : H.bindVals c.structs e [(vP, .ptr q)] [.ptr st.blocks.size 0] = some e₁ := hb
      rw [bindVals_single _ _ _ _ _ (by simp [H.Val.fits])] at hb'
      cases hb'
      exact ⟨_, _, _, hn, ha, hf, hr⟩
    | objAlloc hs' => simp at hs'
    | malloc hs' => simp at hs'
  · cases hs with
    | exit hi => simp [H.stepInst] at hi
    | ub hi => simp [H.stepInst] at hi
    | exhausted hs' => simp at hs'

theorem stepInst_ptrToInt (e : HEnv) (st : H.State) {vP b o : Nat} (he : e[vP]? = some (.ptr b o)) :
    H.stepInst c I e st (.base (.cast .ptrToInt (.var vP) (.int 256))) = .ok [.ptr b o] st := by
  have hv : H.Ty.value (.int 256) = true := by decide
  simp [H.stepInst, H.evalOp, he, H.castVal, hv, H.Val.isScalar]

theorem exec_ptrToInt {e : HEnv} {vP vB b o : Nat} {rest : List HStmt} {st : H.State}
    {o' : BOut H.Val H.State H.Outcome} (ho : o < 2 ^ 256) (he : e[vP]? = some (.ptr b o))
    (h : ExecBodyO (HLang c I) C e
      (⟨[(vB, .int 256)], .base (.cast .ptrToInt (.var vP) (.int 256))⟩ :: rest) st o') :
    ExecBodyO (HLang c I) C (e.insert vB (.ptr b o)) rest st o' := by
  obtain ⟨vals, st₂, e₁, hi, hb, hr⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
    (by simp) (.inl ⟨_, _, stepInst_ptrToInt e st he⟩) h
  have hi' := (stepInst_ptrToInt (c := c) (I := I) e st he).symm.trans hi
  simp only [IRes.ok.injEq] at hi'
  obtain ⟨rfl, rfl⟩ := hi'
  have hb' : H.bindVals c.structs e [(vB, .int 256)] [.ptr b o] = some e₁ := hb
  rw [bindVals_single _ _ _ _ _ (by simpa [H.Val.fits] using ho)] at hb'
  cases hb'
  exact hr

theorem stepInst_add (e : HEnv) (st : H.State) {vB b off : Nat} (he : e[vB]? = some (.ptr b 0)) :
    H.stepInst c I e st (.base (.bin .add (.var vB) (.imm 256 off))) =
      .ok [.ptr b (off % 2 ^ 256)] st := by
  simp [H.stepInst, H.evalOp, he, H.binVal, H.ptrBin, BinOp.generic, H.Val.bits, H.Val.isScalar]

theorem exec_add {e : HEnv} {vB vA b off : Nat} {rest : List HStmt} {st : H.State}
    {o' : BOut H.Val H.State H.Outcome} (he : e[vB]? = some (.ptr b 0))
    (h : ExecBodyO (HLang c I) C e
      (⟨[(vA, .int 256)], .base (.bin .add (.var vB) (.imm 256 off))⟩ :: rest) st o') :
    ExecBodyO (HLang c I) C (e.insert vA (.ptr b (off % 2 ^ 256))) rest st o' := by
  obtain ⟨vals, st₂, e₁, hi, hb, hr⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
    (by simp) (.inl ⟨_, _, stepInst_add e st he⟩) h
  have hi' := (stepInst_add (c := c) (I := I) e st he).symm.trans hi
  simp only [IRes.ok.injEq] at hi'
  obtain ⟨rfl, rfl⟩ := hi'
  have hlt : off % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by positivity)
  have hb' : H.bindVals c.structs e [(vA, .int 256)] [.ptr b (off % 2 ^ 256)] = some e₁ := hb
  rw [bindVals_single _ _ _ _ _ (by simpa [H.Val.fits] using hlt)] at hb'
  cases hb'
  exact hr

theorem range_ptr {st : H.State} {b o len n : Nat} {blk : H.MemBlock} (hb : st.blocks[b]? = some blk)
    (hsz : blk.size = n) (hlen : len ≠ 0) (hle : o + len ≤ n) (hlt : o + len < 2 ^ 256) :
    st.range (.ptr b o) len = some (.at b o) := by
  unfold H.State.range
  rw [if_neg hlen]
  dsimp only
  rw [hb]
  dsimp only
  rw [if_pos ⟨hsz ▸ hle, hlt⟩]

theorem stepInst_mstore (e : HEnv) (st : H.State) {a b o : Nat} {w : Operand}
    (ha : e[a]? = some (.ptr b o)) (hr : st.range (.ptr b o) 32 = some (.at b o)) :
    (∃ v, H.evalOp e w = some v ∧ v.fits (.int 256) = true ∧
        H.stepInst c I e st (.base (.mstore (.var a) w (.int 256))) =
          .ok [] (st.write (.at b o) v.cells)) ∨
      stuckI (H.stepInst c I e st (.base (.mstore (.var a) w (.int 256)))) = true := by
  have hv : H.Ty.value (.int 256) = true := by decide
  rcases hw : H.evalOp e w with _ | v
  · exact .inr (by simp [H.stepInst, evalOp_var', ha, hw, stuckI, H.Val.isScalar])
  · by_cases hf : v.fits (.int 256) = true
    · exact .inl ⟨v, rfl, hf, by simp [H.stepInst, evalOp_var', ha, hw, hv, hf, hr, H.Val.isScalar]⟩
    · exact .inr (by simp [H.stepInst, evalOp_var', ha, hw, hv, hf, stuckI, H.Val.isScalar])

theorem exec_mstore {e : HEnv} {a b o n : Nat} {blk : H.MemBlock} {w : Operand}
    {rest : List HStmt} {st : H.State} {o' : BOut H.Val H.State H.Outcome}
    (ha : e[a]? = some (.ptr b o)) (hb : st.blocks[b]? = some blk) (hsz : blk.size = n)
    (hle : o + 32 ≤ n) (hn : n < 2 ^ 256)
    (h : ExecBodyO (HLang c I) C e (⟨[], .base (.mstore (.var a) w (.int 256))⟩ :: rest) st o') :
    ∃ v, H.evalOp e w = some v ∧ v.fits (.int 256) = true ∧
      ExecBodyO (HLang c I) C e rest (st.write (.at b o) v.cells) o' := by
  have hr : st.range (.ptr b o) 32 = some (.at b o) := range_ptr hb hsz (by decide) hle (Nat.lt_of_le_of_lt hle hn)
  rcases stepInst_mstore (c := c) (I := I) e st (w := w) ha hr with
    ⟨v, hw, hf, hstep⟩ | hstuck
  · obtain ⟨vals, st₂, e₁, hi, hbd, hrest⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
      (by simp) (.inl ⟨_, _, hstep⟩) h
    have hi' := hstep.symm.trans hi
    simp only [IRes.ok.injEq] at hi'
    obtain ⟨rfl, rfl⟩ := hi'
    have hbd' : H.bindVals c.structs e [] [] = some e₁ := hbd
    rw [bindVals_nil] at hbd'
    cases hbd'
    exact ⟨v, hw, hf, hrest⟩
  · obtain ⟨vals, st₂, e₁, hi, -, -⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
      (by simp) (.inr hstuck) h
    have : stuckI (H.stepInst c I e st
        (.base (.mstore (.var a) w (.int 256)))) = true := hstuck
    rw [show H.stepInst c I e st (.base (.mstore (.var a) w (.int 256))) = _ from hi] at this
    simp [stuckI] at this

theorem stepInst_keccak (e : HEnv) (st : H.State) {vB b k : Nat} {bs : ByteArray}
    (he : e[vB]? = some (.ptr b 0)) (hr : st.range (.ptr b 0) k = some (.at b 0))
    (hrb : st.readBytes (.at b 0) k = some bs) :
    H.stepInst c I e st (.base (.evm .keccak256 [.var vB, .imm 256 k])) =
      .ok [.int 256 (fromByteArrayBigEndian (KEC bs) % 2 ^ 256)] st := by
  simp [H.stepInst, H.evalOp, he, H.evmH, EvmOp.arity, EvmOp.memFree, H.State.word,
    H.Val.word, hr, hrb, H.Val.isScalar]

theorem exec_keccak {e : HEnv} {vB vD b k : Nat} {blk : H.MemBlock} {rest : List HStmt}
    {st : H.State} {bs : ByteArray} {o' : BOut H.Val H.State H.Outcome}
    (he : e[vB]? = some (.ptr b 0))
    (hb : st.blocks[b]? = some blk) (hk : k ≠ 0) (hle : k ≤ blk.size) (hn : k < 2 ^ 256)
    (hrb : st.readBytes (.at b 0) k = some bs)
    (h : ExecBodyO (HLang c I) C e
      (⟨[(vD, .int 256)], .base (.evm .keccak256 [.var vB, .imm 256 k])⟩ :: rest) st o') :
    ExecBodyO (HLang c I) C
      (e.insert vD (.int 256 (fromByteArrayBigEndian (KEC bs) % 2 ^ 256)))
      rest st o' := by
  have hr : st.range (.ptr b 0) k = some (.at b 0) := range_ptr hb rfl hk (by omega) (by omega)
  obtain ⟨vals, st₂, e₁, hi, hbd, hrest⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
    (by simp) (.inl ⟨_, _, stepInst_keccak e st he hr hrb⟩) h
  have hi' := (stepInst_keccak (c := c) (I := I) e st he hr hrb).symm.trans hi
  simp only [IRes.ok.injEq] at hi'
  obtain ⟨rfl, rfl⟩ := hi'
  have hlt : fromByteArrayBigEndian (KEC bs) % 2 ^ 256 < 2 ^ 256 :=
    Nat.mod_lt _ (by positivity)
  have hbd' : H.bindVals c.structs e [(vD, .int 256)]
      [.int 256 (fromByteArrayBigEndian (KEC bs) % 2 ^ 256)] = some e₁ := hbd
  rw [bindVals_single _ _ _ _ _ (by simpa [H.Val.fits] using hlt)] at hbd'
  cases hbd'
  exact hrest

end run


/-! ## The scratch block -/

section mem

/-- `st` after the stores of the cells of `vs` into block `b` at the words `i, i + 1, …`. -/
def chainSt (b : Nat) : H.State → Nat → List H.Val → H.State
  | st, _, [] => st
  | st, i, v :: vs => chainSt b (st.write (.at b (32 * i)) v.cells) (i + 1) vs

/-- The state after the window's allocation of `n` bytes at `addr` holding `fresh`, and its
    stores of `vs`. -/
def winSt (st : H.State) (n addr : Nat) (fresh : List UInt8) (vs : List H.Val) : H.State :=
  chainSt st.blocks.size (st.alloc .alloca n addr fresh) 0 vs

theorem write_blk {st : H.State} {b o : Nat} {cs : List H.MByte} {blk : H.MemBlock}
    (hb : st.blocks[b]? = some blk) :
    (st.write (.at b o) cs).blocks[b]? = some (writeBlk o cs blk) := by
  rw [write_get?, hb]
  simp

theorem chainSt_blk (b : Nat) : ∀ (vs : List H.Val) (i : Nat) (st : H.State) (blk : H.MemBlock),
    st.blocks[b]? = some blk → ∃ blk', (chainSt b st i vs).blocks[b]? = some blk' ∧
      blk'.size = blk.size ∧ blk'.bytes.size = blk.bytes.size
  | [], _, _, blk, hb => ⟨blk, hb, rfl, rfl⟩
  | v :: vs, i, st, blk, hb => by
    obtain ⟨blk', h1, h2, h3⟩ :=
      chainSt_blk b vs (i + 1) _ _ (write_blk (o := 32 * i) (cs := v.cells) hb)
    refine ⟨blk', h1, h2, ?_⟩
    rw [h3]
    exact foldl_set_size (32 * i) v.cells 0 blk.bytes

theorem chainSt_addrOf (b : Nat) : ∀ (vs : List H.Val) (i : Nat) (st : H.State),
    (chainSt b st i vs).addrOf = st.addrOf
  | [], _, _ => rfl
  | v :: vs, i, st => by
    show (chainSt b (st.write (.at b (32 * i)) v.cells) (i + 1) vs).addrOf = _
    rw [chainSt_addrOf b vs, addrOf_write]

theorem chainSt_stRel {ρ : Inj} {b : Nat} (hb : ρ.map b = none) :
    ∀ (vs : List H.Val) (i : Nat) {st₀ st : H.State}, StRel ρ st₀ st →
      StRel ρ (chainSt b st₀ i vs) st
  | [], _, _, _, h => h
  | v :: vs, i, _, _, h => chainSt_stRel hb vs (i + 1) (h.write_unmapped_left hb (32 * i) v.cells)

theorem flat_length : ∀ (vs : List H.Val), (∀ v ∈ vs, v.isScalar = true) →
    (vs.flatMap H.Val.cells).length = 32 * vs.length
  | [], _ => rfl
  | v :: vs, hsc => by
    simp only [List.flatMap_cons, List.length_append,
      cells_length v (hsc v (List.mem_cons_self ..)),
      flat_length vs (fun w hw => hsc w (List.mem_cons_of_mem _ hw)), List.length_cons]
    omega

/-- The cells of block `b` after the stores: those of `vs` laid end to end from word `i`, the old
    ones elsewhere. -/
theorem chainSt_cell (b : Nat) : ∀ (vs : List H.Val) (i : Nat) (st : H.State) (blk : H.MemBlock),
    st.blocks[b]? = some blk → 32 * i + 32 * vs.length ≤ blk.bytes.size →
    (∀ v ∈ vs, v.isScalar = true) → ∀ j,
    (chainSt b st i vs).cell b j =
      if 32 * i ≤ j ∧ j < 32 * i + 32 * vs.length then
        ((vs.flatMap H.Val.cells)[j - 32 * i]?).getD (st.cell b j)
      else st.cell b j
  | [], i, st, blk, _, _, _, j => by
    simp only [chainSt, List.length_nil, Nat.mul_zero, Nat.add_zero]
    rw [ite_eq_right (by omega)]
  | v :: vs, i, st, blk, hb, hsz, hsc, j => by
    have hv : v.cells.length = 32 := cells_length v (hsc v (List.mem_cons_self ..))
    obtain ⟨hlt, hblk⟩ := Array.getElem?_eq_some_iff.mp hb
    have hb₁ := write_blk (o := 32 * i) (cs := v.cells) hb
    simp only [List.length_cons] at hsz
    have hsz' : 32 * i + v.cells.length ≤ st.blocks[b].bytes.size := by
      rw [hblk, hv]; omega
    have hsz₁ : 32 * (i + 1) + 32 * vs.length ≤ (writeBlk (32 * i) v.cells blk).bytes.size := by
      simp only [writeBlk, foldl_set_size]; omega
    show (chainSt b (st.write (.at b (32 * i)) v.cells) (i + 1) vs).cell b j = _
    rw [chainSt_cell b vs (i + 1) _ _ hb₁ hsz₁ (fun w hw => hsc w (List.mem_cons_of_mem _ hw)) j,
      cell_write st b (32 * i) v.cells b j hlt hsz']
    have L1 : ∀ m, m < 32 → (v.cells ++ vs.flatMap H.Val.cells)[m]? = v.cells[m]? :=
      fun m hm => List.getElem?_append_left (by omega)
    have L2 : ∀ m, 32 ≤ m → (v.cells ++ vs.flatMap H.Val.cells)[m]? =
        (vs.flatMap H.Val.cells)[m - 32]? := fun m hm => by
      rw [List.getElem?_append_right (by omega), hv]
    have L3 : ∀ m, 32 ≤ m → v.cells[m]? = none := fun m hm => List.getElem?_eq_none (by omega)
    simp only [List.flatMap_cons, List.length_cons, true_and]
    split_ifs with c1 c2 c3 c3
    all_goals first
      | omega
      | rfl
      | (rw [L2 _ (by omega), L3 _ (by omega)]
         have : j - 32 * i - 32 = j - 32 * (i + 1) := by omega
         rw [this]; rfl)
      | (rw [L1 _ (by omega)])
      | (rw [L3 _ (by omega)]; rfl)

theorem winSt_cells (st : H.State) (addr : Nat) (fresh : List UInt8) (vs : List H.Val)
    (hf : fresh.length = vs.length * 32) (hsc : ∀ v ∈ vs, v.isScalar = true) :
    (winSt st (vs.length * 32) addr fresh vs).cellsAt st.blocks.size 0 (32 * vs.length) =
      vs.flatMap H.Val.cells := by
  have hblk : (st.alloc .alloca (vs.length * 32) addr fresh).blocks[st.blocks.size]? =
      some ⟨vs.length * 32, (fresh.map H.MByte.byte).toArray, addr, .alloca⟩ := by
    rw [alloc_get?]
    simp
  have hsz : 32 * 0 + 32 * vs.length ≤ ((fresh.map H.MByte.byte).toArray).size := by
    simp [hf]; omega
  obtain ⟨blk', hb', -, hb2⟩ := chainSt_blk st.blocks.size vs 0 _ _ hblk
  obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp hb'
  unfold winSt
  rw [cellsAt_eq hlt]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, flat_length vs hsc]
  · intro j h1 h2
    have hj : j < 32 * vs.length := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
    rw [chainSt_cell st.blocks.size vs 0 _ _ hblk hsz hsc j]
    rw [ite_eq_left ⟨by omega, by omega⟩]
    simp [List.getElem?_eq_getElem h2]

theorem mapM_some_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    rcases hf : f a with _ | b
    · rw [hf] at h; simp at h
    rcases hl : l.mapM f with _ | rs
    · rw [hf, hl] at h; simp at h
    rw [hf, hl] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [mapM_some_length f l hl]

/-- The bytes of the window the stores wrote: the words' big-endian bytes, end to end. -/
def winBytes (st : H.State) (n addr : Nat) (fresh : List UInt8) (vs : List H.Val) : ByteArray :=
  ⟨((vs.flatMap fun v => (wordBytes ((winSt st n addr fresh vs).word v)).toList)).toArray⟩

theorem mapM_val?_append (a : Nat → Nat) : ∀ (l₁ l₂ : List H.MByte) (r₁ r₂ : List UInt8),
    l₁.mapM (fun c : H.MByte => c.val? a) = some r₁ → l₂.mapM (fun c : H.MByte => c.val? a) = some r₂ →
    (l₁ ++ l₂).mapM (fun c : H.MByte => c.val? a) = some (r₁ ++ r₂)
  | [], l₂, r₁, r₂, h1, h2 => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h1
    subst h1
    exact h2
  | c :: l₁, l₂, r₁, r₂, h1, h2 => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h1
    obtain ⟨y, hy, ys, hys, rfl⟩ := h1
    simp only [List.cons_append, List.mapM_cons, Option.bind_eq_bind, hy, Option.bind_some,
      mapM_val?_append a l₁ l₂ ys r₂ hys h2, Option.pure_def]

/-- The cells of stored scalars, end to end, are read as their words' bytes. -/
theorem mapM_val?_flatMap_cells (st : H.State) : ∀ l : List H.Val, (∀ v ∈ l, v.isScalar = true) →
    (l.flatMap H.Val.cells).mapM (fun c : H.MByte => c.val? st.addrOf) =
      some (l.flatMap fun v => (wordBytes (st.word v)).toList)
  | [], _ => rfl
  | v :: l, h => by
    simp only [List.flatMap_cons]
    exact mapM_val?_append _ _ _ _ _ (cells_val _ v (h v (List.mem_cons_self ..)))
      (mapM_val?_flatMap_cells st l fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem winSt_readBytes (st : H.State) (n k addr : Nat) (fresh : List UInt8) (vs : List H.Val)
    (hn : n = vs.length * 32) (hk : k = 32 * vs.length) (hf : fresh.length = vs.length * 32)
    (hsc : ∀ v ∈ vs, v.isScalar = true) :
    (winSt st n addr fresh vs).readBytes (.at st.blocks.size 0) k =
      some (winBytes st n addr fresh vs) := by
  subst hn hk
  simp only [H.State.readBytes, H.State.cells, winSt_cells st addr fresh vs hf hsc,
    mapM_val?_flatMap_cells _ vs hsc, Option.map_some, winBytes]

theorem winSt_word_eq {ρ : Inj} {st' st : H.State} (hs : StRel ρ st' st) {v' v : H.Val}
    (hv : ValRel ρ v' v) (n addr : Nat) (fresh : List UInt8) (vs : List H.Val) :
    (winSt st' n addr fresh vs).word v' = st.word v := by
  have h := hv.word_eq hs
  rw [← h]
  cases hv with
  | int => rfl
  | agg _ => rfl
  | cref => rfl
  | ptr hm =>
    simp only [H.State.word, H.Val.word]
    unfold winSt
    rw [chainSt_addrOf, addrOf_alloc, ite_eq_right (hs.lt_left hm).ne]

/-- The window's allocation and stores leave the states related at the same world. -/
theorem winSt_stRel {ρ : Inj} {st' st : H.State} (hs : StRel ρ st' st) (n addr : Nat)
    (fresh : List UInt8) (vs : List H.Val) : StRel ρ (winSt st' n addr fresh vs) st :=
  chainSt_stRel hs.dom_fresh vs 0 (hs.alloc_left .alloca n addr fresh)

end mem


/-! ## Running the window -/

section win

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

theorem evalOp_insert_ne (e : HEnv) {x : Nat} (v : H.Val) {w : Operand}
    (h : ∀ y ∈ w.ids, y ≠ x) : H.evalOp (e.insert x v) w = H.evalOp e w := by
  cases w with
  | var y =>
    simp only [H.evalOp, insert_get]
    rw [ite_eq_right (h y (by simp [Operand.ids])).symm]
  | imm => rfl

theorem mapM_evalOp_insert_ne (e : HEnv) {x : Nat} (v : H.Val) :
    ∀ {ws : List Operand}, (∀ w ∈ ws, ∀ y ∈ w.ids, y ≠ x) →
      ws.mapM (H.evalOp (e.insert x v)) = ws.mapM (H.evalOp e)
  | [], _ => rfl
  | w :: ws, h => by
    simp only [List.mapM_cons, evalOp_insert_ne e v (h w (List.mem_cons_self ..)),
      mapM_evalOp_insert_ne e v (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))]

theorem sizeOf_arr (structs : List (String × List Ty)) (k : Nat) :
    H.sizeOf structs H.sizeFuel (.array (.int 256) k) = some (k * 32) := by
  rfl

/-- The stores after the first: they evaluate the words, never halt, and leave the environment
    but for the addresses. -/
theorem storeStmts_run {vB b n : Nat} (ws : List Operand) :
    ∀ (i : Nat) (vAs : List Nat) (rest : List HStmt) (e : HEnv) (st : H.State)
      (blk : H.MemBlock) (o : BOut H.Val H.State H.Outcome),
    vAs.length = ws.length → e[vB]? = some (.ptr b 0) → st.blocks[b]? = some blk →
    blk.size = n → blk.bytes.size = n → 32 * (i + ws.length) ≤ n → n < 2 ^ 256 → vB ∉ vAs →
    vAs.Nodup → (∀ w ∈ ws, ∀ x ∈ w.ids, x ≠ vB ∧ x ∉ vAs) →
    ExecBodyO (HLang c I) C e (storeStmts vB i ws vAs ++ rest) st o →
    ∃ vs' e₁, ws.mapM (H.evalOp e) = some vs' ∧ (∀ v ∈ vs', v.isScalar = true) ∧
      (∀ x, x ∉ vAs → e₁[x]? = e[x]?) ∧
      ExecBodyO (HLang c I) C e₁ rest (chainSt b st i vs') o := by
  induction ws with
  | nil =>
    intro i vAs rest e st blk o hl he hb hsz hbs hle hn hvB hnd hwv h
    have : vAs = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst this
    exact ⟨[], e, rfl, (by intro v hv; cases hv), fun _ _ => rfl, by simpa [storeStmts, chainSt] using h⟩
  | cons w ws ih =>
    intro i vAs rest e st blk o hl he hb hsz hbs hle hn hvB hnd hwv h
    cases vAs with
    | nil => simp at hl
    | cons vA vAs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl hle
      simp only [storeStmts, List.cons_append] at h
      have hoff : 32 * i % 2 ^ 256 = 32 * i := Nat.mod_eq_of_lt (by omega)
      have h1 := exec_add he h
      rw [hoff] at h1
      have he1 : (e.insert vA (.ptr b (32 * i)))[vA]? = some (.ptr b (32 * i)) := by
        simp
      obtain ⟨v, hw, hfit, h2⟩ := exec_mstore he1 hb hsz (by omega) hn h1
      have hvA : vB ≠ vA := fun hh => hvB (by rw [hh]; exact List.mem_cons_self ..)
      have hwA : ∀ w' ∈ ws, ∀ y ∈ w'.ids, y ≠ vA := fun w' hw' y hy hh =>
        (hwv w' (List.mem_cons_of_mem _ hw') y hy).2 (by rw [hh]; exact List.mem_cons_self ..)
      obtain ⟨vs'', e₁, hmap, hscs, henv, hexec⟩ := ih (i + 1) vAs rest (e.insert vA (.ptr b (32 * i)))
        (st.write (.at b (32 * i)) v.cells) (writeBlk (32 * i) v.cells blk) o hl
        (by rw [insert_get, ite_eq_right (Ne.symm hvA)]; exact he) (write_blk hb) hsz
        (by simp only [writeBlk, foldl_set_size]; exact hbs) (by omega) hn
        (fun hh => hvB (List.mem_cons_of_mem _ hh)) (List.nodup_cons.mp hnd).2
        (fun w' hw' y hy => ⟨(hwv w' (List.mem_cons_of_mem _ hw') y hy).1, fun hh =>
          (hwv w' (List.mem_cons_of_mem _ hw') y hy).2 (List.mem_cons_of_mem _ hh)⟩) h2
      have hwA' : ∀ y ∈ w.ids, y ≠ vA := fun y hy hh =>
        (hwv w (List.mem_cons_self ..) y hy).2 (by rw [hh]; exact List.mem_cons_self ..)
      rw [evalOp_insert_ne e _ hwA'] at hw
      rw [mapM_evalOp_insert_ne e _ hwA] at hmap
      refine ⟨v :: vs'', e₁, ?_, ?_, fun x hx => ?_, hexec⟩
      · simp [List.mapM_cons, hw, hmap]
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact H.Val.isScalar_of_fits hfit
        · exact hscs u hu
      · rw [henv x (fun hh => hx (List.mem_cons_of_mem _ hh)), insert_get,
          ite_eq_right (fun hh => hx (by rw [← hh]; exact List.mem_cons_self ..))]

theorem window_run {ws : List Operand} {vP vB vD : Nat} {vAs : List Nat} {rest : List HStmt}
    (hne : ws ≠ []) (hlen : vAs.length + 1 = ws.length) (hnd : (vP :: vB :: vAs).Nodup)
    (hwv : ∀ w ∈ ws, ∀ x ∈ w.ids, x ≠ vP ∧ x ≠ vB ∧ x ∉ vAs)
    {e : HEnv} {st : H.State} {o : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C e (winStmts ws vP vB vAs vD ++ rest) st o) :
    ∃ vs' addr fresh e₁, ws.mapM (H.evalOp e) = some vs' ∧ (∀ v ∈ vs', v.isScalar = true) ∧
      H.AddrOk addr (ws.length * 32) ∧ fresh.length = ws.length * 32 ∧
      e₁[vD]? = some (.int 256 (fromByteArrayBigEndian
        (KEC (winBytes st (ws.length * 32) addr fresh vs')) % 2 ^ 256)) ∧
      (∀ x, x ≠ vD → x ≠ vP → x ≠ vB → x ∉ vAs → e₁[x]? = e[x]?) ∧
      ExecBodyO (HLang c I) C e₁ rest (winSt st (ws.length * 32) addr fresh vs') o := by
  cases ws with
  | nil => exact absurd rfl hne
  | cons w₀ ws' =>
    simp only [winStmts, List.cons_append, List.append_assoc,
      List.length_cons] at h
    obtain ⟨n, addr, fresh, hn, ha, hf, h1⟩ := exec_alloca h
    have hn' : n = (w₀ :: ws').length * 32 := Option.some.inj (hn.symm.trans (sizeOf_arr _ _))
    subst hn'
    simp only [List.length_cons] at hlen ha hf ⊢
    obtain ⟨hnP, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hnB, hndA⟩ := List.nodup_cons.mp hnd'
    have hlt : (ws'.length + 1) * 32 < 2 ^ 256 := by have := ha.2; omega
    have he₁ : (e.insert vP (.ptr st.blocks.size 0))[vP]? = some (.ptr st.blocks.size 0) := by
      simp
    have h2 := exec_ptrToInt (by decide) he₁ h1
    have he₂ : ((e.insert vP (.ptr st.blocks.size 0)).insert vB (.ptr st.blocks.size 0))[vB]? =
        some (.ptr st.blocks.size 0) := by simp
    have hblk : (st.alloc .alloca ((ws'.length + 1) * 32) addr fresh).blocks[st.blocks.size]? =
        some ⟨(ws'.length + 1) * 32, (fresh.map H.MByte.byte).toArray, addr, .alloca⟩ := by
      rw [alloc_get?]; simp
    obtain ⟨v₀, hw₀, hfit₀, h3⟩ := exec_mstore (n := (ws'.length + 1) * 32) he₂ hblk rfl
      (by omega) hlt h2
    obtain ⟨vs'', e₃, hmap, hscs, henv, h4⟩ := storeStmts_run (b := st.blocks.size)
      (n := (ws'.length + 1) * 32) ws' 1 vAs _ _ _ _ _ (by omega) he₂ (write_blk hblk) rfl
      (by simp only [writeBlk, foldl_set_size]; simp [hf]) (by omega) hlt
      (fun hh => hnB hh) hndA
      (fun w hw x hx => ⟨(hwv w (List.mem_cons_of_mem _ hw) x hx).2.1,
        (hwv w (List.mem_cons_of_mem _ hw) x hx).2.2⟩) h3
    obtain ⟨blk₃, hb₃, hsz₃, -⟩ := chainSt_blk st.blocks.size vs'' 1 _ _
      (write_blk (o := 0) (cs := v₀.cells) hblk)
    have he₃ : e₃[vB]? = some (.ptr st.blocks.size 0) := by
      rw [henv vB hnB, he₂]
    have hsc' : ∀ u ∈ v₀ :: vs'', u.isScalar = true := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact H.Val.isScalar_of_fits hfit₀
      · exact hscs u hu
    have hlenv : (v₀ :: vs'').length = ws'.length + 1 := by
      have := mapM_some_length _ _ hmap
      simp only [List.length_cons, this]
    have hrb := winSt_readBytes st ((ws'.length + 1) * 32) (32 * (ws'.length + 1)) addr fresh
      (v₀ :: vs'') (by rw [hlenv]) (by rw [hlenv]) (by rw [hlenv]; exact hf) hsc'
    have h5 := exec_keccak he₃ hb₃ (by omega) (by simp only [writeBlk] at hsz₃; omega) (by omega)
      (by exact hrb) h4
    have hwP : ∀ w ∈ w₀ :: ws', ∀ y ∈ w.ids, y ≠ vP := fun w hw y hy => (hwv w hw y hy).1
    have hwB : ∀ w ∈ w₀ :: ws', ∀ y ∈ w.ids, y ≠ vB := fun w hw y hy => (hwv w hw y hy).2.1
    have hwB' : ∀ w ∈ ws', ∀ y ∈ w.ids, y ≠ vB := fun w hw y hy =>
      hwB w (List.mem_cons_of_mem _ hw) y hy
    have hwP' : ∀ w ∈ ws', ∀ y ∈ w.ids, y ≠ vP := fun w hw y hy =>
      hwP w (List.mem_cons_of_mem _ hw) y hy
    refine ⟨v₀ :: vs'', addr, fresh, _, ?_, ?_, ha, hf, ?_, ?_, h5⟩
    · rw [mapM_evalOp_insert_ne _ _ hwB', mapM_evalOp_insert_ne _ _ hwP'] at hmap
      rw [evalOp_insert_ne _ _ (hwB w₀ (List.mem_cons_self ..)),
        evalOp_insert_ne _ _ (hwP w₀ (List.mem_cons_self ..))] at hw₀
      simp [List.mapM_cons, hw₀, hmap]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact H.Val.isScalar_of_fits hfit₀
      · exact hscs u hu
    · simp
    · intro x hxD hxP hxB hxA
      rw [insert_get, ite_eq_right (Ne.symm hxD), henv x hxA, insert_get,
        ite_eq_right (Ne.symm hxB), insert_get, ite_eq_right (Ne.symm hxP)]

end win

end Fe.Sonatina.Stage3.Place.S11a
