import Fe.Sonatina.CheckBlock
import Fe.Sonatina.Link2.EntryInitArgs
import Fe.Sonatina.Link2.EventsLog

/-!
# The init section of a contract with an immutable field (templates B1 and B3 for one immutable word)

`init` gives each immutable field a value, and the deployed code is the runtime code followed by those values
(`serialize_init_immutables_into_buffer`, `crates/mir/src/runtime/synthetic.rs`).  fe-spec's `initEntry` means the same:
a buffer, a cell per immutable field that `init` writes, the cells stored into the buffer, the buffer's bytes returned.

The template `initOkImm` is for one immutable field, a `u256`, that `init` sets to one of its arguments:

- the contract (`immField?`): one immutable word, a field of type `u256`, the only effect of `init`;
- the body of `init` (`immBodyOk`): it stores its argument into the field, and does nothing else;
- the init ABI function (`immAbi?`): the decoding of the constructor arguments as in template B3 (`initAbiArgsWith?`),
  then (`immTail?`) a zeroed buffer of 32 bytes, an object for the field, the call of the user init on the decoded argument
  and the object (`immInitFn`), the object's value stored into the buffer, and the buffer returned;
- the root function (`immRoot?`): the call of the ABI function, then `evm_malloc (size + 32)`, the runtime code copied to
  its start and the buffer after it, and `evm_return` of the whole.

`initOkImm_deploy`: an init section the template accepts refines the model's constructor (`HRefinesDeployFe`), the
immutable word after the runtime code.  `size`, the length of the runtime code, is at most `2 ^ 253`, so that the root's
allocation is within the heap budget.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp ExecBody
  ExecBlocks ExecFunc BOut FOut MByte Special)

/-! ## The checks -/

/-- The contract's one immutable word: a field of type `u256` in the code, the only effect of `init`.  The effect's
    provider and the field's type. -/
def immField? (P : Program) : Option (Nat × TypeId) :=
  match P.contract.init.effects.toList with
  | [⟨q, _, .contractField i⟩] =>
    (P.contract.fields[i]?).bind fun field =>
      if P.contract.codeSlotCount = 1 ∧ field.space = .code ∧ field.slot.val.toNat = 0 ∧
          int256Mem32? P field.ty = some false then some (q, field.ty) else none
  | _ => none

/-- The body of `init` stores its one argument, a `u256`, into the place of the effect `q`, and does nothing else. -/
def immBodyOk (P : Program) (f : FuncId) (q : Nat) : Bool :=
  match (P.funcs[f]?).bind Func.body? with
  | some b =>
    b.paramCount == 1 && b.drops.all (·.updates.isEmpty) &&
      match b.inputs.toList, b.roots.toList, b.blocks[b.entry]? with
      | [⟨.param 0 _ false, .value i⟩], [⟨.provider bd, _, _, _⟩], some ⟨_, stmts, .return none⟩ =>
        bd.provider == q && (match bd.source with | .contractField _ => true | _ => false) &&
          ((b.values[i]?).bind fun v => int256Mem32? P v.ty) == some false &&
          match stmts.toList with
          | [⟨_, .define v (.forward x)⟩, ⟨_, .store ⟨.root 0, path, _⟩ y⟩, ⟨_, .define u (.const c)⟩] =>
            decide (x.value = i ∧ y.value = v ∧ path = #[] ∧ i < b.values.size ∧ v < b.values.size ∧
              u < b.values.size) && (match constOf? c with | some .unit => true | _ => false)
          | _ => false
      | _, _, _ => false
  | none => false

/-- The user init `g`, against a body `immBodyOk` accepts: `jump b`, block `b` `obj.store o x; return`, for the parameters
    `x`, the argument, and `o`, the field's object. -/
def immInitFn (M : HModule) (g : String) : Bool :=
  match M.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [(x, _), (o, _)], some ⟨_, [], [], .base (.jump b)⟩ =>
      match f.block? b with
      | some ⟨_, [], [⟨[], .objStore (.int 256) (.var o') (.var x')⟩], .base (.ret [])⟩ =>
        decide (o' = o ∧ x' = x ∧ x ≠ o)
      | _ => false
    | _, _ => false
  | none => false

/-- The rest of the init ABI function's decoding block and the block after it, for one immutable word: `p = evm_malloc 32;
    a = ptr_to_int p; memzero a 32; o = obj.alloc i256; call g x o; y = obj.load o; m, z = umulo 0 32; br z _ c`, block `c`
    `d = add a m; mstore d y; return a`, where `x` holds the decoded field `field`, which `init` gets.  The heap budget it
    uses, `used` the decoder's. -/
def immTail? (M : HModule) (field : Nat) (f : HFunc) (ex : List (Nat × Nat × Class)) (stmts : List HStmt) (term : HTerm)
    (used : Nat) : Option Nat :=
  match stmts, term with
  | [⟨[(p, _)], .base (.malloc (.imm 256 32))⟩, ⟨[(a, _)], .base (.cast .ptrToInt (.var p') (.int 256))⟩,
      ⟨[], .base (.memzero (.var a') (.imm 256 32))⟩, ⟨[(o, _)], .objAlloc (.int 256)⟩,
      ⟨[], .base (.call g [.var x, .var o'])⟩, ⟨[(y, _)], .objLoad (.int 256) (.var o'')⟩,
      ⟨[(m, _), (z, _)], .base (.ovf .umulo (.imm 256 0) (.imm 256 32))⟩], .base (.br (.var z') _ c) =>
    match f.block? c with
    | some ⟨_, [], [⟨[(d, _)], .base (.bin .add (.var a'') (.var m'))⟩,
        ⟨[], .base (.mstore (.var d') (.var y') (.int 256))⟩], .base (.ret [.var a'''])⟩ =>
      if (p' = p ∧ a' = a ∧ o' = o ∧ o'' = o ∧ z' = z ∧ a'' = a ∧ m' = m ∧ d' = d ∧ y' = y ∧ a''' = a) ∧
          [x, p, a, o, y, m, z, d].Nodup ∧ ex.find? (·.1 == field) = some (field, x, .word 256 false) ∧
          immInitFn M g = true ∧ used + 32 < Fe.Sonatina.H.heapBudget then
        some (used + 32)
      else none
    | _ => none
  | _, _ => none

/-- The init ABI function `abi` of a contract with one immutable word: the decoding of the constructor arguments
    (`initAbiArgsWith?`) with the tail `immTail?`.  The heap budget it uses. -/
def immAbi? (P : Program) (M : HModule) (fns : List FnRec) (abi : String) : Option Nat :=
  P.contract.init.decode.bind fun dec =>
    match immField? P, P.contract.init.argFields.toList with
    | some (q, _), [field] =>
      if codeArgsTyOk P dec.inputTy = true ∧ immBodyOk P P.contract.init.func q = true then
        initAbiArgsWith? P M fns abi dec (immTail? M field)
      else none
    | _, _ => none

/-- The init section's root function for one immutable word: after the prologue, `t = call abi; x = sym_addr e;
    y = sym_size e; n, z = uaddo y 32; br z _ c`, block `c` `p = evm_malloc n; a = ptr_to_int p; evm_code_copy a x y;
    d = add a y; evm_mcopy d t 32; evm_return a n`.  The ABI function and the embed. -/
def immRoot? (f : HFunc) : Option (String × String) :=
  (prologue? f).bind fun b =>
    match f.block? b with
    | some ⟨_, [], [⟨[(t, _)], .base (.call abi [])⟩, ⟨[(x, _)], .base (.symAddr e)⟩, ⟨[(y, _)], .base (.symSize e')⟩,
        ⟨[(n, _), (z, _)], .base (.ovf .uaddo (.var y') (.imm 256 32))⟩], .base (.br (.var z') _ c)⟩ =>
      match f.block? c with
      | some ⟨_, [], [⟨[(p, _)], .base (.malloc (.var n'))⟩, ⟨[(a, _)], .base (.cast .ptrToInt (.var p') (.int 256))⟩,
          ⟨[], .base (.evm .codeCopy [.var a1, .var x', .var y1])⟩, ⟨[(d, _)], .base (.bin .add (.var a2) (.var y2))⟩,
          ⟨[], .base (.evm .mcopy [.var d', .var t', .imm 256 32])⟩],
          .base (.evmReturn (.var a3) (.var n''))⟩ =>
        if (e' = e ∧ y' = y ∧ z' = z ∧ n' = n ∧ p' = p ∧ a1 = a ∧ x' = x ∧ y1 = y ∧ a2 = a ∧ y2 = y ∧ d' = d ∧
            t' = t ∧ a3 = a ∧ n'' = n) ∧ [t, x, y, n, z, p, a, d].Nodup then some (abi, e) else none
      | _ => none
    | _ => none

/-- The embed whose code the init section's root function `entry` of `M` puts first in the code it returns. -/
def immEmbed? (M : HModule) (entry : String) : Option String :=
  ((M.func? entry).bind immRoot?).map (·.2)

/-- The init section of `M` from its root function `entry` against `P`'s init plan, for a contract with one immutable word
    that `init` sets to its argument, the plan table's record of the root function its own.  The plan table has no record of
    the ABI function: it returns the buffer's address, for which the compiler's record has no class (a gap), and the check
    and its proof use none. -/
def initOkImm (P : Program) (M : HModule) (entry : String) (fns : List FnRec) : Bool :=
  match (M.func? entry).bind immRoot? with
  | some (abi, _) =>
    synthOk fns entry .initRoot &&
      match immAbi? P M fns abi with
      | some used => decide (used ≤ 2 ^ 254)
      | none => false
  | none => false

/-! ## H's memory -/

section Mem

open Fe.Sonatina Fe.Sonatina.H

/-- Block `b` of `st` is there, with `n` bytes. -/
def Blk (st : H.State) (b n : Nat) : Prop :=
  ∃ blk, st.blocks[b]? = some blk ∧ blk.size = n ∧ blk.bytes.size = n

theorem Blk.lt {st : H.State} {b n : Nat} (h : Blk st b n) : b < st.blocks.size := by
  obtain ⟨_, h, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp h).1

theorem Blk.write {st : H.State} {b n : Nat} (h : Blk st b n) (r : H.Range) (cs : List MByte) :
    Blk (st.write r cs) b n := by
  cases r with
  | empty => exact h
  | «at» b' o =>
    obtain ⟨blk, h1, h2, h3⟩ := h
    unfold Blk
    rw [write_blocks_get?, h1]
    simp only [Option.map_some, Option.some.injEq, exists_eq_left']
    split
    · exact ⟨h2, by dsimp only; rw [foldl_set_size, h3]⟩
    · exact ⟨h2, h3⟩

theorem Blk.push {st st' : H.State} {b n : Nat} {x : MemBlock} (h : Blk st b n) (hs : st'.blocks = st.blocks.push x) :
    Blk st' b n := by
  obtain ⟨blk, h1, h2⟩ := h
  exact ⟨blk, by rw [hs, Array.getElem?_push_lt (Array.getElem?_eq_some_iff.mp h1).1, (Array.getElem?_eq_some_iff.mp h1).2], h2⟩

theorem Blk.range {st : H.State} {b n o len : Nat} (h : Blk st b n) (h0 : len ≠ 0) (h1 : o + len ≤ n)
    (h2 : n < 2 ^ 256) : st.range (.ptr b o) len = some (.at b o) := by
  obtain ⟨blk, hb, hs, -⟩ := h
  unfold H.State.range
  rw [ite_eq_right h0]
  simp only [hb, hs]
  rw [ite_eq_left ⟨h1, Nat.lt_of_le_of_lt h1 h2⟩]

/-- The cells a write leaves where it wrote. -/
theorem cellsAt_write_same {st : H.State} {b n o len : Nat} {cs : List MByte} (h : Blk st b n) (hl : cs.length = len)
    (hf : o + len ≤ n) : (st.write (.at b o) cs).cellsAt b o len = cs := by
  have hlt := h.lt
  have hsz : o + cs.length ≤ st.blocks[b].bytes.size := by
    obtain ⟨blk, hb, -, hs⟩ := h
    rw [(Array.getElem?_eq_some_iff.mp hb).2, hs, hl]; exact hf
  rw [cellsAt_eq (by rw [write_blocks_size]; exact hlt)]
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [cell_write st b o cs b (o + i) hlt hsz, ite_eq_left ⟨rfl, Nat.le_add_right _ _⟩, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem h2, Option.getD_some]

/-- The cells a write leaves elsewhere. -/
theorem cellsAt_write_other {st : H.State} {b n o b' o' len : Nat} {cs : List MByte} (h : Blk st b n)
    (hf : o + cs.length ≤ n) (hb' : b' < st.blocks.size) (hd : b' ≠ b ∨ o' + len ≤ o ∨ o + cs.length ≤ o') :
    (st.write (.at b o) cs).cellsAt b' o' len = st.cellsAt b' o' len := by
  have hlt := h.lt
  have hsz : o + cs.length ≤ st.blocks[b].bytes.size := by
    obtain ⟨blk, hb, -, hs⟩ := h
    rw [(Array.getElem?_eq_some_iff.mp hb).2, hs]; exact hf
  rw [cellsAt_eq (by rw [write_blocks_size]; exact hb'), cellsAt_eq hb']
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [cell_write st b o cs b' (o' + i) hlt hsz]
  split
  · next hc =>
    rw [List.getElem?_eq_none (by rcases hd with hd | hd | hd <;> first | exact absurd hc.1 hd | omega)]
    rfl
  · rfl

theorem cellsAt_push {st st' : H.State} {b o len : Nat} {x : MemBlock} (hb : b < st.blocks.size)
    (hs : st'.blocks = st.blocks.push x) : st'.cellsAt b o len = st.cellsAt b o len := by
  simp only [H.State.cellsAt, hs, Array.getElem?_push_lt hb, Array.getElem?_eq_getElem hb]

theorem cellsAt_add (st : H.State) (b o m n : Nat) :
    st.cellsAt b o (m + n) = if b < st.blocks.size then st.cellsAt b o m ++ st.cellsAt b (o + m) n else [] := by
  split
  · next h => simp [cellsAt_eq h, List.range_add, Nat.add_assoc]
  · next h => simp [H.State.cellsAt, Array.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- Cells that hold plain bytes read as those bytes. -/
theorem readBytes_bytes {st : H.State} {r : H.Range} {len : Nat} {bs : ByteArray}
    (h : st.cells r len = bs.toList.map .byte) : st.readBytes r len = some bs := by
  unfold H.State.readBytes
  rw [h, mapM_val?_map st.addrOf MByte.byte id (fun _ => rfl)]
  simp only [List.map_id, Option.map_some, Option.some.injEq]
  rw [Reasoning.Theory.byteArray_toList_eq]

/-- Cells that hold an integer of 256 bits load as it. -/
theorem load_int {st : H.State} {b o n : Nat} (hn : n < 2 ^ 256) (h : st.cellsAt b o 32 = (H.Val.int 256 n).cells) :
    st.load b o (.int 256) = some (.int 256 n) := by
  have hcs : (H.Val.int 256 n).cells = (H.wordBytes n).toList.map MByte.byte := rfl
  have hne : (H.wordBytes n).toList ≠ [] := by
    intro he
    have hl := toList_length (H.wordBytes n)
    rw [he, H.wordBytes_size] at hl
    simp at hl
  unfold H.State.load
  dsimp only
  rw [h, hcs, mapM_val?_map st.addrOf MByte.byte id (fun _ => rfl)]
  have hf : fragsOf ((H.wordBytes n).toList.map MByte.byte) = none := by
    cases hl : (H.wordBytes n).toList with
    | nil => exact absurd hl hne
    | cons c l => simp [fragsOf]
  rw [hf]
  have hw : (uInt256OfByteArray ⟨((H.wordBytes n).toList.map id).toArray⟩).toNat = n := by
    have hba : (⟨((H.wordBytes n).toList.map id).toArray⟩ : ByteArray) = H.wordBytes n := by
      rw [List.map_id, Reasoning.Theory.byteArray_toList_eq]
    rw [hba, H.wordBytes, Reasoning.Theory.uInt256OfByteArray_toByteArray, UInt256.toNat_ofNat_of_lt hn]
  simp only [hw, hn, ↓reduceIte]

end Mem

/-! ## Runs of the compiler's code -/

section Run

open Fe.Sonatina Fe.Sonatina.H

variable {S : HSection} {I : ExecutionEnv} {env : HEnv} {st st' : H.State} {rest : List HStmt} {o : BOut}

theorem body_ok {s : HStmt} {vals : List H.Val} (hs : s.inst.special = Special.none)
    (hi : stepInst S.ctx I env st s.inst = .ok vals st') (h : ExecBody S I env (s :: rest) st o) :
    ∃ env', bindVals S.module.structs env s.dsts vals = some env' ∧ ExecBody S I env' rest st' o := by
  rcases body_cons hs h with ⟨v, s2, e, h1, h2, h3⟩ | ⟨e, h1, -⟩ | ⟨h1, -⟩ <;> rw [hi] at h1 <;> cases h1
  exact ⟨_, h2, h3⟩

theorem body_none {i : HInst} (hs : i.special = Special.none) (hi : stepInst S.ctx I env st i = .ok [] st')
    (h : ExecBody S I env (⟨[], i⟩ :: rest) st o) : ExecBody S I env rest st' o := by
  obtain ⟨env', hb, hr⟩ := body_ok (s := ⟨[], i⟩) hs hi h
  obtain ⟨-, rfl⟩ := bindVals_nil_iff hb
  exact hr

theorem body_one {v : Nat} {t : Fe.Sonatina.Ty} {i : HInst} {x : H.Val} (hs : i.special = Special.none)
    (hi : stepInst S.ctx I env st i = .ok [x] st') (h : ExecBody S I env (⟨[(v, t)], i⟩ :: rest) st o) :
    ExecBody S I (env.insert v x) rest st' o := by
  obtain ⟨env', hb, hr⟩ := body_ok (s := ⟨[(v, t)], i⟩) hs hi h
  obtain rfl := bindVals_one hb
  exact hr

theorem body_two {u v : Nat} {t t' : Fe.Sonatina.Ty} {i : HInst} {x y : H.Val} (hs : i.special = Special.none)
    (hi : stepInst S.ctx I env st i = .ok [x, y] st') (h : ExecBody S I env (⟨[(u, t), (v, t')], i⟩ :: rest) st o) :
    ExecBody S I ((env.insert u x).insert v y) rest st' o := by
  obtain ⟨env', hb, hr⟩ := body_ok (s := ⟨[(u, t), (v, t')], i⟩) hs hi h
  unfold bindVals at hb
  split at hb
  · cases hb; exact hr
  · cases hb

/-- `evm_malloc` of an integer within the heap budget. -/
theorem body_malloc {v n bits : Nat} {t : Fe.Sonatina.Ty} {a : Fe.Sonatina.Operand}
    (ha : evalOp env a = some (.int bits n)) (hb : st.heapReq + align32 n < heapBudget)
    (h : ExecBody S I env (⟨[(v, t)], .base (.malloc a)⟩ :: rest) st o) :
    ∃ st2, Blk st2 st.blocks.size n ∧ (∃ x, st2.blocks = st.blocks.push x) ∧ st2.world = st.world ∧
      st2.heapReq = st.heapReq + align32 n ∧ n < 2 ^ 256 ∧
      ExecBody S I (env.insert v (.ptr st.blocks.size 0)) rest st2 o := by
  cases h with
  | malloc hs hv _ hbud hadd hf hbv hr =>
    cases hs
    rw [ha] at hv; cases hv
    obtain rfl := bindVals_one hbv
    simp only [H.State.word, H.Val.word] at hadd hf hr
    refine ⟨_, ?_, ?_, ?_, ?_, ?_, hr⟩
    · exact ⟨_, Array.getElem?_push_size, rfl, by simp [hf]⟩
    · exact ⟨_, rfl⟩
    · rfl
    · rfl
    · have := hadd.2; omega
  | exhausted hs hv _ hbud =>
    cases hs
    rw [ha] at hv; cases hv
    simp only [H.State.word, H.Val.word] at hbud
    omega
  | step hi => simp [stepInst] at hi
  | exit hi => simp [stepInst] at hi
  | ub hi => simp [stepInst] at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | call hs => cases hs
  | callHalt hs => cases hs

theorem size_int (ss : List (String × List Fe.Sonatina.Ty)) : H.sizeOf ss sizeFuel (.int 256) = some 32 := by
  simp [H.sizeOf, sizeFuel]

theorem hType_int (ss : List (String × List Fe.Sonatina.Ty)) : H.Ty.hType ss sizeFuel (.int 256) = true := by
  simp [H.Ty.hType, sizeFuel, widths]

/-- `obj.alloc i256`. -/
theorem body_objAlloc {v : Nat} {t : Fe.Sonatina.Ty}
    (h : ExecBody S I env (⟨[(v, t)], .objAlloc (.int 256)⟩ :: rest) st o) :
    ∃ st2, Blk st2 st.blocks.size 32 ∧ (∃ x, st2.blocks = st.blocks.push x) ∧ st2.world = st.world ∧
      st2.heapReq = st.heapReq ∧ ExecBody S I (env.insert v (.ptr st.blocks.size 0)) rest st2 o := by
  cases h with
  | objAlloc hs hn _ hf hbv hr =>
    cases hs
    rename_i n _ _ _
    obtain rfl := bindVals_one hbv
    have hn : n = 32 := by rw [size_int] at hn; exact (Option.some.inj hn).symm
    subst hn
    refine ⟨_, ?_, ?_, ?_, ?_, hr⟩
    · exact ⟨_, Array.getElem?_push_size, rfl, by simp [hf]⟩
    · exact ⟨_, rfl⟩
    · rfl
    · rfl
  | step hi => simp [stepInst] at hi
  | exit hi => simp [stepInst] at hi
  | ub hi => simp [stepInst] at hi
  | alloca hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs
  | call hs => cases hs
  | callHalt hs => cases hs

theorem ptr_scalar (b n : Nat) : (H.Val.ptr b n).isScalar = true := rfl

theorem step_ptrToInt {c : H.Ctx} {x : Fe.Sonatina.Operand} {b n : Nat} (h : evalOp env x = some (.ptr b n)) :
    stepInst c I env st (.base (.cast .ptrToInt x (.int 256))) = .ok [.ptr b n] st := by
  simp [stepInst, h, castVal, H.Ty.value, H.Val.isScalar, widths]

theorem step_addPtr {c : H.Ctx} {x y : Fe.Sonatina.Operand} {b n k : Nat} (h : evalOp env x = some (.ptr b n))
    (hy : evalOp env y = some (.int 256 k)) (hk : n + k < 2 ^ 256) :
    stepInst c I env st (.base (.bin .add x y)) = .ok [.ptr b (n + k)] st := by
  simp [stepInst, h, hy, H.Val.isScalar, ptrOffset_binVal st b n k hk]

theorem step_objStore {c : H.Ctx} {x y : Fe.Sonatina.Operand} {b n : Nat} (hx : evalOp env x = some (.ptr b 0))
    (hy : evalOp env y = some (.int 256 n)) (hn : n < 2 ^ 256) (hb : Blk st b 32) :
    stepInst c I env st (.objStore (.int 256) x y) = .ok [] (st.write (.at b 0) (H.Val.int 256 n).cells) := by
  have hf : H.Val.fitsIn c.structs (.int 256 n) (.int 256) = true := by simpa [H.Val.fitsIn] using hn
  simp [stepInst, hx, hy, ptr_scalar, hType_int, hf, size_int,
    hb.range (o := 0) (len := 32) (by decide) (by decide) (by decide)]

theorem step_objLoad {c : H.Ctx} {x : Fe.Sonatina.Operand} {b n : Nat} (hx : evalOp env x = some (.ptr b 0))
    (hn : n < 2 ^ 256) (hb : Blk st b 32) (hc : st.cellsAt b 0 32 = (H.Val.int 256 n).cells) :
    stepInst c I env st (.objLoad (.int 256) x) = .ok [.int 256 n] st := by
  have hw : (st.cellsAt b 0 32).all MByte.written = true := by
    rw [hc]
    simp only [H.Val.cells, List.all_eq_true, List.mem_map]
    rintro _ ⟨i, _, rfl⟩
    rfl
  simp only [stepInst, hx, ptr_scalar, hType_int, size_int, hb.range (o := 0) (len := 32) (by decide) (by decide) (by decide), hw]
  simp [H.State.loadTy, load_int hn hc, sizeFuel]

theorem step_mstore {c : H.Ctx} {x y : Fe.Sonatina.Operand} {b n : Nat} (hx : evalOp env x = some (.ptr b 0))
    (hy : evalOp env y = some (.int 256 n)) (hn : n < 2 ^ 256) (hb : Blk st b 32) :
    stepInst c I env st (.base (.mstore x y (.int 256))) = .ok [] (st.write (.at b 0) (H.Val.int 256 n).cells) := by
  have hf : H.Val.fits (.int 256 n) (.int 256) = true := by simpa [H.Val.fits] using hn
  have hv : H.Ty.value (.int 256) = true := by simp [H.Ty.value, widths]
  simp [stepInst, hx, hy, ptr_scalar, hf, hv,
    hb.range (o := 0) (len := 32) (by decide) (by decide) (by decide)]

theorem step_memzero {c : H.Ctx} {x : Fe.Sonatina.Operand} {b : Nat} (hx : evalOp env x = some (.ptr b 0))
    (hb : Blk st b 32) :
    stepInst c I env st (.base (.memzero x (.imm 256 32))) =
      .ok [] (st.writeBytes (.at b 0) ⟨Array.replicate 32 0⟩) := by
  have h32 : evalOp env (.imm 256 32) = some (.int 256 32) := rfl
  simp [stepInst, hx, h32, H.Val.isScalar, H.State.word, H.Val.word,
    hb.range (o := 0) (len := 32) (by decide) (by decide) (by decide)]

theorem step_umulo0 {c : H.Ctx} :
    stepInst c I env st (.base (.ovf .umulo (.imm 256 0) (.imm 256 32))) = .ok [.int 256 0, .int 1 0] st := by
  simp [stepInst, evalOp, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, Fe.Sonatina.OvfOp.eval, Fe.Sonatina.wrap]

/-- The run of a user init `immInitFn` accepts: it stores its argument into the object. -/
theorem immInitFn_run {g : String} {b n : Nat} {out : FOut} (h : immInitFn S.module g = true) (hb : Blk st b 32)
    (hn : n < 2 ^ 256) (he : ExecFunc S I g [.int 256 n, .ptr b 0] st out) :
    out = .ret [] (st.write (.at b 0) (H.Val.int 256 n).cells) := by
  unfold immInitFn at h
  cases hf : S.module.func? g with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h
    dsimp only at h
    split at h
    · next x tx o tyo id bB hp hhead =>
      split at h
      · next id' o' x' hblk =>
        obtain ⟨rfl, rfl, hxo⟩ := of_decide_eq_true h
        cases he with
        | mk hf' he₀ hbv hr =>
          rw [hf] at hf'; cases hf'
          rw [hhead] at he₀; cases he₀
          rw [hp] at hbv
          have henv : ∀ {e : HEnv}, bindVals S.module.structs {} [(x', tx), (o', tyo)] [.int 256 n, .ptr b 0] = some e →
              e[x']? = some (.int 256 n) ∧ e[o']? = some (.ptr b 0) := by
            intro e h
            unfold bindVals at h
            split at h
            · cases h
              refine ⟨?_, Std.TreeMap.getElem?_insert_self⟩
              show ((_ : HEnv).insert o' _)[x']? = _
              rw [insert_ne hxo.symm]
              exact Std.TreeMap.getElem?_insert_self
            · cases h
          obtain ⟨hx, ho⟩ := henv hbv
          rcases blocks_empty (block?_head hhead) rfl rfl hr with ⟨d, ht, hr⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ <;>
            simp only [stepTerm] at ht <;> cases ht
          obtain ⟨bo, hbd, hbt⟩ := blockTail_of_blocks hblk hr
          have hnil := body_none rfl (step_objStore (by simpa [evalOp] using ho) (by simpa [evalOp] using hx) hn hb) hbd
          cases hnil
          rcases hbt with ⟨_, _, _, hc, ht, -⟩ | ⟨_, _, _, hc, ht, rfl⟩ | ⟨_, _, _, hc, ht, -⟩ | ⟨_, hc, -⟩ <;> cases hc <;>
            simp [stepTerm] at ht
          subst ht
          rfl
      · cases h
    · cases h

end Run

/-! ## The specification -/

section Spec

/-- `initEntry` after the arguments, for one immutable word of type `ty` that the effect `q` gives: the buffer, the
    field's cell, the user's `init`, the cell stored into the buffer, the buffer's bytes. -/
def immRest (P : Program) (q : Nat) (ty : TypeId) (host : Fe.Host.Host Env World) (args : Array Value) :
    InterpM Env World ByteArray := do
  let buffer ← liftHost (host.alloc 32)
  let cell ← newCell ty (some (.int 0))
  let _ ← callFunc P host P.contract.init.func args #[(q, .cell cell [])]
  storeBytes P host (P.types.size + 1) buffer ty (← readCell cell [])
  liftHost (host.memRead buffer 32)

theorem immField?_some {P : Program} {q : Nat} {ty : TypeId} (h : immField? P = some (q, ty)) :
    ∃ ety i field, P.contract.init.effects = #[⟨q, ety, .contractField i⟩] ∧ P.contract.fields[i]? = some field ∧
      P.contract.codeSlotCount = 1 ∧ field.space = .code ∧ field.slot.val.toNat = 0 ∧ field.ty = ty ∧
      int256Mem32? P ty = some false := by
  unfold immField? at h
  split at h
  · next q' ety i he =>
    obtain ⟨field, hf, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hc =>
      cases h
      obtain ⟨h1, h2, h3, h4⟩ := hc
      exact ⟨ety, i, field, by rw [← Array.toArray_toList (xs := P.contract.init.effects), he], hf, h1, h2, h3, rfl, h4⟩
    · cases h
  · cases h

/-- The model's constructor, for one immutable word. -/
theorem initEntry_imm {P : Program} {q : Nat} {ty : TypeId} (h : immField? P = some (q, ty)) {dec : InitDecode}
    (hd : P.contract.init.decode = some dec) (host : Fe.Host.Host Env World) :
    initEntry P host = initArgsSpec P host dec (immRest P q ty host) := by
  obtain ⟨ety, i, field, heff, hfield, hcnt, hsp, hslot, rfl, hty⟩ := immField?_some h
  obtain ⟨info, ml, hti, hk, -, -⟩ := int256Mem32?_some hty
  have hz : (zeroValue P (P.types.size + 1) field.ty : InterpM Env World Value) = pure (.int 0) := by
    simp only [zeroValue, Fold.typeInfo_eq hti, pure_bind, hk]
  unfold initEntry initArgsSpec immRest payGuard
  simp only [hd, heff, hfield, hcnt, hsp, hz, expectSome_some, pure_bind, bind_assoc, Nat.one_mul,
    List.mapM_toArray, List.mapM_cons, List.mapM_nil, BEq.rfl, ite_true, map_bind, map_pure,
    gt_iff_lt, show (0 < 32) = True from eq_true (by decide)]
  have hmf : ∀ {α β : Type} (e : String) (k : α → InterpM Env World β), (malformed e >>= k) = malformed e :=
    fun _ _ => rfl
  have hone : ∀ (f : ContractField × Nat → InterpM Env World PUnit) (y : ContractField × Nat)
      (A : Array (ContractField × Nat)), A = #[y] → Array.forM f A 0 (0 + 1) = f y := by
    rintro f y _ rfl; simp [Array.forM]
  have hfor := fun f c => hone f (field, c) _ (show (#[((q, Ref.cell c []), some (field, c))] :
    Array ((Nat × Ref) × Option (ContractField × Nat))).filterMap (fun x => x.2) = #[(field, c)] by simp)
  simp only [List.map_toArray, List.filterMap_toArray', List.size_toArray, List.map_cons, List.map_nil,
    List.filterMap_cons, List.filterMap_nil, List.length_cons, List.length_nil, hmf]
  simp only [hfor, hslot, Nat.zero_mul, Nat.add_zero, bind_assoc]
  split
  · congr 1
  · rfl

/-- The user `init` that `immBodyOk` accepts, on the integer `n` and the field's cell: the cell holds `n`. -/
theorem immBody_returns {P : Program} {f : FuncId} {q : Nat} (h : immBodyOk P f q = true)
    (host : Fe.Host.Host Env World) (I : ExecutionEnv) {s : InterpState} (w : World) {cell : Nat} (n : Int)
    (hc : cell < s.cells.size) :
    ReturnsTo P host I f #[.int n] #[(q, .cell cell [])] [] s w unitValue (s.setCell cell (.int n)) w := by
  unfold immBodyOk at h
  split at h
  · next b hfb =>
    obtain ⟨func, hfunc, hbody⟩ := Option.bind_eq_some_iff.mp hfb
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hpc, hdr⟩, h⟩ := h
    split at h
    · next pty i bd mu rty rnm blkp stmts hin hro hbl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hbp, hbs⟩, hvi⟩, h⟩ := h
      split at h
      · next id1 v x id2 path pty2 y id3 u c hst =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨h, hconst⟩ := h
        obtain ⟨hx, hy, rfl, hi, hv, hu⟩ := of_decide_eq_true h
        have hflags := noFlags_of hdr
        obtain ⟨owner, proj, dimpl, res, hk⟩ : ∃ owner proj dimpl res, func.kind = .body owner proj dimpl res b :=
          body?_some hbody
        have hin' : b.inputs = #[⟨.param 0 pty false, .value i⟩] := by rw [← Array.toArray_toList (xs := b.inputs), hin]
        have hro' : b.roots = #[⟨.provider bd, mu, rty, rnm⟩] := by rw [← Array.toArray_toList (xs := b.roots), hro]
        have hst' : ∀ k, stmts[k]? = stmts.toList[k]? := fun k => by rw [Array.getElem?_toList]
        rw [hst] at hst'
        obtain ⟨vi, hvi1, hvi2⟩ := Option.bind_eq_some_iff.mp hvi
        obtain ⟨info, ml, hti, hki, -, -⟩ := int256Mem32?_some hvi2
        have hmat : (materialize P vi.ty (.int n) : InterpM Env World Value) = pure (.int n) :=
          materialize_nonCap (by rw [hti]; rfl) (by simp [capTy, hti, hki])
        let fr0 : Frame :=
          { func := f, body := b, block := b.entry, stmt := 0, env := Array.replicate b.values.size none,
            roots := #[some (.cell cell [])], borrows := #[], pending := none, sessions := #[],
            flags := (b.drops.map (·.flags)).getD #[] }
        let fr1 := fr0.setVal i (.int n)
        have hsz0 : fr0.env.size = b.values.size := by simp [fr0]
        have hr1 : fr1.roots[0]? = some (some (.cell cell [])) :=
          setVal_roots_keep (bd := bd) (info := ⟨.provider bd, mu, rty, rnm⟩) rfl (by simp [fr0, hro']) rfl
        have hent : EnterOk P host I f #[.int n] #[(q, .cell cell [])] s w fr1 s w := by
          obtain ⟨fi, hsrc⟩ : ∃ fi, bd.source = .contractField fi := by
            revert hbs
            cases bd.source with
            | contractField fi => exact fun _ => ⟨fi, rfl⟩
            | _ => intro h; cases h
          have hfind : (#[(q, Ref.cell cell [])] : Array (Nat × Ref)).find? (fun e => e.1 == bd.provider) =
              some (q, .cell cell []) := by simp [hbp]
          have hfl : (fr0.applyFlags (.blockStart b.entry) : InterpM Env World Frame) = pure fr0 :=
            applyFlags_eq (fr := fr0) hflags _
          have hval : (fr0.valueTy i : InterpM Env World TypeId) = pure vi.ty := by
            simp only [Frame.valueTy, fr0, hvi1, expectSome_some, map_pure]
          have hdef : (fr0.define i (.int n) : InterpM Env World Frame) = pure fr1 := define_eq (by rw [hsz0]; exact hi)
          unfold EnterOk enter
          simp only [hfunc, expectSome_some, pure_bind, hk, hpc, List.size_toArray, List.length_cons, List.length_nil,
            hro', hin', List.mapM_toArray, List.mapM_cons, List.mapM_nil, hsrc, hfind, Option.map_some, map_pure]
          rw [ite_eq_right (by decide)]
          rw [show (Frame.mk f b b.entry 0 (Array.replicate b.values.size none) #[some (.cell cell [])] #[] none #[] []
            ((Option.map (fun x => x.flags) b.drops).getD #[])) = fr0 from rfl, hfl]
          have hone : ∀ (g : Frame → Input → InterpM Env World Frame) (x : Input),
              Array.foldlM g fr0 #[x] 0 (0 + 1) = g fr0 x := by
            intro g x; simp
          simp only [pure_bind, hone, hval]
          rw [show (#[Value.int n])[0]? = some (Value.int n) from rfl]
          simp only [expectSome_some, pure_bind, hmat, hdef]
          rfl
        let fr2 := (fr1.setVal v (.int n)).succ
        let fr3 := fr2.succ
        let fr4 := (fr3.setVal u unitValue).succ
        have hx1 : fr1.env[x.value]? = some (some (.int n)) := by rw [hx]; exact setVal_env_self (by rw [hsz0]; exact hi)
        have hsz1 : fr1.env.size = b.values.size := by simp [fr1, hsz0]
        have hbl' : ∀ k, fr0.block = k → b.blocks[k]? = some ⟨blkp, stmts, .return none⟩ := by rintro _ rfl; exact hbl
        have s1 : StepTo P host I ⟨[fr1]⟩ s w ⟨[fr2]⟩ s w :=
          stepTo_forward P host I (id := id1) ⟨hflags, hbl, hst' 0, rfl⟩ hx1 (by rw [hsz1]; exact hv)
        have hr2 : fr2.roots[0]? = some (some (.cell cell [])) :=
          setVal_roots_keep (x := .int n) (bd := bd) (info := ⟨.provider bd, mu, rty, rnm⟩) hr1 (by
            show b.roots[0]? = _; rw [hro']; rfl) rfl
        have s2 : Steps P host I ⟨[fr2]⟩ s w ⟨[fr3]⟩ (s.setCell cell (.int n)) w :=
          steps_storeCell P host I (id' := id2) (pty := pty2) (op := y) (k := 0) ⟨hflags, hbl, hst' 1, rfl⟩
            (by show b.roots[0]? = _; rw [hro']; rfl) hr2
            (by rw [hy]; exact setVal_env_self (by rw [hsz1]; exact hv)) hc
        obtain ⟨cv, hcv⟩ : ∃ _ : Unit, constOf? c = some .unit := by
          revert hconst; split
          · next h => exact fun _ => ⟨(), h⟩
          · intro h; cases h
        have s3 : StepTo P host I ⟨[fr3]⟩ (s.setCell cell (.int n)) w ⟨[fr4]⟩ (s.setCell cell (.int n)) w :=
          stepTo_const P host I (id := id3) ⟨hflags, hbl, hst' 2, rfl⟩ hcv rfl (by
            show u < (fr1.setVal v (.int n)).env.size; rw [setVal_env_size, hsz1]; exact hu)
        refine ⟨fr1, s, w, fr4, hent, .step s1 (s2.trans (.single s3)), ?_⟩
        exact atReturn_of (ret := none) hflags hbl (hst' 3) rfl rfl rfl rfl rfl
      · cases h
    · cases h
  · cases h

theorem ba_ext_get! {a b : ByteArray} (hs : a.size = b.size) (h : ∀ i < a.size, a.get! i = b.get! i) : a = b := by
  refine ByteArray.ext (Array.ext hs fun i h1 h2 => ?_)
  have hg : ∀ (x : ByteArray) (hi : i < x.data.size), x.get! i = x.data[i] := fun x hi => by
    change x.data[i]! = x.data[i]
    exact getElem!_pos x.data i hi
  rw [← hg a h1, ← hg b h2]
  exact h i h1

/-- Reading the bytes just written, within the memory. -/
theorem read_write_same (bs m : ByteArray) (a : Nat) (h0 : bs.size ≠ 0) (h : a + bs.size ≤ m.size) :
    (bs.write 0 m a bs.size).readWithPadding a bs.size = bs := by
  have hsz := byteArray_write_size bs m a h0 h
  refine ba_ext_get! (readWithPadding_size_of_le _ _ _ (by rw [hsz]; exact h)) fun i hi => ?_
  rw [readWithPadding_size_of_le _ _ _ (by rw [hsz]; exact h)] at hi
  rw [readWithPadding_get!_of_le _ _ _ _ (by rw [hsz]; exact h) hi, byteArray_write_get! _ _ _ _ h0 h (by omega),
    ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, Nat.add_sub_cancel_left]

/-- `initEntry` after the arguments, for an `init` that `immBodyOk` accepts, on the integer `n`: it returns `n`'s word,
    the world changed in memory only. -/
theorem immRest_exec {P : Program} {q : Nat} {ty : TypeId} (hty : int256Mem32? P ty = some false)
    (hb : immBodyOk P P.contract.init.func q = true) (regionLen : Nat) (creations : List (String × ByteArray))
    (I : ExecutionEnv) (s : InterpState) {w : World} (n : Int) (hm : w.memory.size + 32 < 2 ^ 256) :
    ∃ s' w', (((immRest P q ty (specHost regionLen creations) #[.int n]).run s).run).exec I w =
        some (.ok (.ok (natBytes ((Sem.IntTy.mk 256 false).pattern n) 32, s'), w')) ∧ WorldEq w' w := by
  obtain ⟨info, ml, hti, hk, hml, hms⟩ := int256Mem32?_some hty
  let w1 : World := { w with memory := w.memory ++ ⟨Array.replicate 32 0⟩ }
  let s1 : InterpState := { s with cells := s.cells.push (some (.int 0)), tys := s.tys.push ty }
  let s2 := s1.setCell s.cells.size (.int n)
  let bs := natBytes ((Sem.IntTy.mk 256 false).pattern n) 32
  let w2 : World := { w1 with memory := bs.write 0 w1.memory w.memory.size 32 }
  have hsz1 : w1.memory.size = w.memory.size + 32 := by
    rw [show w1.memory = w.memory ++ ⟨Array.replicate 32 0⟩ from rfl, byteArray_append_size]; rfl
  have hbs : bs.size = 32 := natBytes_size _ _
  have hlt : w.memory.size < 2 ^ 256 := by omega
  have halloc : ((specHost regionLen creations).alloc 32).exec I w = some (.ok (w.memory.size, w1)) := by
    have h32 : (UInt256.ofNat 32).toNat = 32 := by decide
    dsimp only [specHost, Fe.EVM.alloc]
    simp only [Fe.M.exec_bind, Fe.M.exec_get, h32, ite_eq_left (show w.memory.size + 32 < UInt256.size from hm),
      Fe.M.exec_set, Fe.M.exec_pure, UInt256.toNat_ofNat_of_lt hlt, w1]
  have hwrite : ((specHost regionLen creations).memWrite w.memory.size bs).exec I w1 = some (.ok ((), w2)) := by
    dsimp only [specHost, Fe.EVM.mstoreBytes]
    simp only [Fe.M.exec_modify, UInt256.toNat_ofNat_of_lt hlt, hbs, w2]
  have hread : ((specHost regionLen creations).memRead w.memory.size 32).exec I w2 = some (.ok (bs, w2)) := by
    dsimp only [specHost]
    simp only [Fe.M.exec_bind, Fe.M.exec_get, Fe.M.exec_pure]
    have h := read_write_same bs w1.memory w.memory.size (by rw [hbs]; decide) (by rw [hbs, hsz1])
    rw [hbs] at h
    rw [show w2.memory = bs.write 0 w1.memory w.memory.size 32 from rfl, h]
  have hc : s.cells.size < s1.cells.size := by simp [s1]
  refine ⟨s2, w2, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  unfold immRest
  rw [exec_bind_ok (exec_liftHost.trans (by rw [halloc]))]
  rw [exec_bind_ok (s' := s1) (w' := w1) (a := s.cells.size) (by rw [newCell_run]; rfl)]
  rw [exec_bind_ok (callFunc_returnsTo (immBody_returns hb (specHost regionLen creations) I w1 n hc))]
  rw [exec_bind_ok (s' := s2) (w' := w1) (a := .int n) (by
    rw [readCell_run (s := s2) (x := .int n) (setCell_self hc) rfl]; rfl)]
  rw [exec_bind_ok (s' := s2) (w' := w2) (a := ()) (by
    unfold storeBytes
    simp only [Fold.typeInfo_eq hti, memLayout, hml, expectSome_some, pure_bind, hk, hms]
    exact exec_liftHost.trans (by rw [hwrite]))]
  exact exec_liftHost.trans (by rw [hread])

end Spec

/-! ## Variables of an environment of insertions -/

theorem ev_here {e : HEnv} {k : Nat} {v : Fe.Sonatina.H.Val} : evalOp (e.insert k v) (.var k) = some v :=
  Std.TreeMap.getElem?_insert_self

theorem ev_skip {e : HEnv} {k a : Nat} {v r : Fe.Sonatina.H.Val} (hk : k ≠ a) (h : evalOp e (.var a) = some r) :
    evalOp (e.insert k v) (.var a) = some r :=
  (insert_ne hk).trans h

/-- The value of a variable in an environment of insertions, the variables distinct by `h`. -/
local macro "ev" h:ident : tactic =>
  `(tactic| (repeat first | exact ev_here | refine ev_skip (by simp [$h:ident]) ?_))

/-! ## The init ABI function -/

section Abi

open Fe.Sonatina Fe.Sonatina.H

variable {S : HSection} {I : ExecutionEnv}

/-- What a run of the init ABI function leaves: it returns the address of a block of 32 bytes that holds the bytes `bs`
    the model's constructor returns, the worlds related, at most `used` bytes of heap requested; or it halts as the
    constructor exits. -/
def ImmPost (used : Nat) (o : FOut) (r : Option (Except (Exit World) (Except SpecError (ByteArray × InterpState) × World))) :
    Prop :=
  (∃ b st' bs s' w', o = .ret [.ptr b 0] st' ∧ r = some (.ok (.ok (bs, s'), w')) ∧ Blk st' b 32 ∧ bs.size = 32 ∧
      st'.cellsAt b 0 32 = bs.toList.map .byte ∧ st'.heapReq ≤ used ∧ WorldRel w' st') ∨
    ∃ out e, o = .halt out ∧ r = some (.error e) ∧ OutMatches out e

theorem immTail?_some {M : HModule} {field : Nat} {f : HFunc} {ex : List (Nat × Nat × Class)} {stmts : List HStmt}
    {term : HTerm} {used n : Nat} (h : immTail? M field f ex stmts term used = some n) :
    ∃ p a o y m z d x g c id t1 t2 t3 t4 t5 t6 t7 b',
      stmts = [⟨[(p, t1)], .base (.malloc (.imm 256 32))⟩, ⟨[(a, t2)], .base (.cast .ptrToInt (.var p) (.int 256))⟩,
        ⟨[], .base (.memzero (.var a) (.imm 256 32))⟩, ⟨[(o, t3)], .objAlloc (.int 256)⟩,
        ⟨[], .base (.call g [.var x, .var o])⟩, ⟨[(y, t4)], .objLoad (.int 256) (.var o)⟩,
        ⟨[(m, t5), (z, t6)], .base (.ovf .umulo (.imm 256 0) (.imm 256 32))⟩] ∧ term = .base (.br (.var z) b' c) ∧
      f.block? c = some ⟨id, [], [⟨[(d, t7)], .base (.bin .add (.var a) (.var m))⟩,
        ⟨[], .base (.mstore (.var d) (.var y) (.int 256))⟩], .base (.ret [.var a])⟩ ∧
      [x, p, a, o, y, m, z, d].Nodup ∧ ex.find? (·.1 == field) = some (field, x, .word 256 false) ∧
      immInitFn M g = true ∧ used + 32 < heapBudget ∧ n = used + 32 := by
  unfold immTail? at h
  split at h
  · next hc =>
    split at h
    · next hb =>
      split at h
      · next hk =>
        cases h
        obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hnd, hex, hg, hu⟩ := hk
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, hb, hnd, hex, hg, hu, rfl⟩
      · cases h
    · cases h
  · cases h

theorem int256_cells_length (v : Nat) : (H.Val.int 256 v).cells.length = 32 := by
  simp [H.Val.cells, toList_length, H.wordBytes_size]

/-- The last block of the tail: the word stored into the buffer, the buffer returned. -/
theorem immTail_store {f : HFunc} {env : HEnv} {prev : Option Nat} {c id d a m y b v : Nat} {t : Fe.Sonatina.Ty}
    {st : H.State} {o : FOut}
    (hblk : f.block? c = some ⟨id, [], [⟨[(d, t)], .base (.bin .add (.var a) (.var m))⟩,
      ⟨[], .base (.mstore (.var d) (.var y) (.int 256))⟩], .base (.ret [.var a])⟩)
    (h : ExecBlocks S I f env prev c st o) (ha : evalOp env (.var a) = some (.ptr b 0))
    (hm : evalOp env (.var m) = some (.int 256 0)) (hy : evalOp env (.var y) = some (.int 256 v)) (hda : d ≠ a)
    (hdy : d ≠ y) (hv : v < 2 ^ 256) (hb : Blk st b 32) :
    o = .ret [.ptr b 0] (st.write (.at b 0) (H.Val.int 256 v).cells) := by
  obtain ⟨bo, hbd, hbt⟩ := blockTail_of_blocks hblk h
  have hbd := body_one rfl (step_addPtr ha hm (Nat.two_pow_pos 256)) hbd
  have hbd := body_none rfl (step_mstore (b := b) ev_here (ev_skip hdy hy) hv hb) hbd
  have hra := ev_skip (v := .ptr b (0 + 0)) hda ha
  cases hbd
  rcases hbt with ⟨_, _, _, hc, ht, -⟩ | ⟨_, _, _, hc, ht, rfl⟩ | ⟨_, _, _, hc, ht, -⟩ | ⟨_, hc, -⟩ <;> cases hc <;>
    simp only [stepTerm, List.mapM_cons, List.mapM_nil, hra] at ht <;> cases ht
  rfl

/-- A run of the tail `immTail?` accepts, the argument the integer `v`: it returns the address of a block of 32 bytes that
    holds `v`'s word. -/
theorem immTail_run {field : Nat} {f : HFunc} {ex : List (Nat × Nat × Class)} {stmts : List HStmt} {term : HTerm}
    {used n id v : Nat} {env : HEnv} {st : H.State} {bo : BOut} {o : FOut}
    (h : immTail? S.module field f ex stmts term used = some n) (hbd : ExecBody S I env stmts st bo)
    (hbt : BlockTail S I f id term bo o) (hv : v < 2 ^ 256)
    (hx : ∀ x, ex.find? (·.1 == field) = some (field, x, .word 256 false) → env[x]? = some (.int 256 v))
    (hreq : st.heapReq ≤ used) :
    ∃ b st', o = .ret [.ptr b 0] st' ∧ Blk st' b 32 ∧ st'.cellsAt b 0 32 = (H.wordBytes v).toList.map .byte ∧
      st'.heapReq ≤ n ∧ st'.world = st.world := by
  obtain ⟨p, a, oo, y, m, z, d, x, g, c, id', t1, t2, t3, t4, t5, t6, t7, b', rfl, rfl, hblk, hnd, hex, hg, hu, rfl⟩ :=
    immTail?_some h
  have hnd := List.nodup_reverse.mpr hnd
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
  have hxv : evalOp env (.var x) = some (.int 256 v) := hx x hex
  have h32 : align32 32 = 32 := by decide
  obtain ⟨s1, hb1, ⟨x1, hp1⟩, hw1, hr1, -, hbd⟩ := body_malloc (n := 32) rfl (by rw [h32]; omega) hbd
  have hbd := body_one rfl (step_ptrToInt (b := st.blocks.size) (n := 0) (by simp [evalOp])) hbd
  have hbd := body_none rfl (step_memzero (b := st.blocks.size) (by simp [evalOp]) hb1) hbd
  obtain ⟨s2, hs2⟩ : ∃ s2, s1.writeBytes (.at st.blocks.size 0) ⟨Array.replicate 32 0⟩ = s2 := ⟨_, rfl⟩
  have hb2 : Blk s2 st.blocks.size 32 := hs2 ▸ hb1.write _ _
  have hw2 : s2.world = s1.world := by rw [← hs2]; rfl
  have hr2 : s2.heapReq = s1.heapReq := by rw [← hs2]; rfl
  rw [hs2] at hbd
  obtain ⟨s3, hbo3, ⟨x3, hp3⟩, hw3, hr3, hbd⟩ := body_objAlloc hbd
  have hb3 := hb2.push hp3
  have hargs : ∀ {e : HEnv} {vs : List H.Val}, evalOp e (.var x) = some (.int 256 v) →
      evalOp e (.var oo) = some (.ptr s2.blocks.size 0) →
      [Operand.var x, Operand.var oo].mapM (evalOp e) = some vs → vs = [.int 256 v, .ptr s2.blocks.size 0] := by
    intro e vs h1 h2 h
    simpa [h1, h2, eq_comm] using h
  rcases body_call hbd with ⟨vs, vals, s4, env4, hvs, hcall, hbv, hbd⟩ | ⟨vs, out, hvs, hcall, -⟩
  · cases hargs (by ev hnd; exact hxv) ev_here hvs
    cases immInitFn_run hg hbo3 hv hcall
    obtain ⟨-, rfl⟩ := bindVals_nil_iff hbv
    have hlen := int256_cells_length v
    have hc4 := cellsAt_write_same hbo3 hlen (Nat.le_refl 32)
    have hb4 := hb3.write (.at s2.blocks.size 0) (H.Val.int 256 v).cells
    have hbo4 := hbo3.write (.at s2.blocks.size 0) (H.Val.int 256 v).cells
    have hbd := body_one rfl (step_objLoad (b := s2.blocks.size) (n := v) ev_here hv hbo4 hc4) hbd
    have hbd := body_two rfl step_umulo0 hbd
    cases hbd
    rcases hbt with ⟨_, _, _, hc, ht, hbt⟩ | ⟨_, _, _, hc, ht, -⟩ | ⟨_, _, _, hc, ht, -⟩ | ⟨_, hc, -⟩ <;> cases hc <;>
      simp [stepTerm, ev_here, H.Val.isScalar, H.State.word, H.Val.word] at ht
    subst ht
    obtain rfl := immTail_store hblk hbt (b := st.blocks.size) (v := v) (by ev hnd) (by ev hnd) (by ev hnd)
      (by simp [hnd]) (by simp [hnd]) hv hb4
    refine ⟨_, _, rfl, hb4.write _ _, cellsAt_write_same hb4 hlen (Nat.le_refl 32), ?_, ?_⟩
    · show s3.heapReq ≤ used + 32
      rw [hr3, hr2, hr1, h32]; omega
    · show s3.world = st.world
      rw [hw3, hw2, hw1]
  · cases hargs (by ev hnd; exact hxv) ev_here hvs
    cases immInitFn_run hg hbo3 hv hcall

theorem mapM_one {args fields : Array Value} {field : Nat} {v : Value} (hs : args.size = 1)
    (h0 : args[0]? = fields[field]?) (hf : fields[field]? = some v) : args = #[v] := by
  rw [hf] at h0
  apply Array.ext
  · simpa using hs
  · intro i h1 h2
    have hi : i = 0 := by simp at h2; exact h2
    subst hi
    simpa using (Array.getElem?_eq_some_iff.mp h0).2

/-- The init ABI function of a contract with one immutable word against the model's constructor. -/
theorem immAbi_sim {P : Program} {fns : List FnRec} {abi : String} {w : World} {st : H.State} {o : FOut} {used : Nat}
    (h : immAbi? P S.module fns abi = some used) (he : ExecFunc S I abi [] st o)
    (hrel : StRel ({ structs := S.module.structs } : W) {} w st) (initLen : Nat)
    (hown : S.symbols.lookup "." = some (0, initLen)) (hinit : initLen < 2 ^ 256) (hcode : I.code.size < 2 ^ 256)
    (creations : List (String × ByteArray)) :
    ImmPost used o ((((initEntry P (specHost initLen creations)).run {}).run).exec I w) := by
  unfold immAbi? at h
  obtain ⟨dec, hdec, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next q ty field hfield hargs =>
    split at h
    · next hc =>
      obtain ⟨hcaTy, hbody⟩ := hc
      rw [initEntry_imm hfield hdec]
      obtain ⟨_, _, _, _, _, _, _, _, _, hty⟩ := immField?_some hfield
      refine initArgs_sim hcaTy h he hrel initLen hown hinit hcode creations (immRest P q ty (specHost initLen creations))
        (fun out e hm => .inr ⟨out, e, rfl, rfl, hm⟩) ?_
      intro f ex stmts term used' id env bo G s' w' st' fields args ht hbd hbt hrel' hused hex hargs' hsz
      obtain ⟨p, a, oo, y, m, z, d, x, g, c, id', _, _, _, _, _, _, _, _, -, -, -, -, hfind, -, hu, hn⟩ :=
        immTail?_some ht
      have haf : P.contract.init.argFields = #[field] := by
        rw [← Array.toArray_toList (xs := P.contract.init.argFields), hargs]
      obtain ⟨fv, hv, hfv, henv, hvr⟩ := hex field x _ hfind
      obtain ⟨n, rfl, rfl⟩ : ∃ n : Int, fv = .int n ∧ hv = .int 256 ((Sem.IntTy.mk 256 false).pattern n) := by
        cases fv <;> cases hv <;> simp [ValRel] at hvr
        obtain ⟨rfl, rfl, -⟩ := hvr
        exact ⟨_, rfl, rfl⟩
      have hpat : (Sem.IntTy.mk 256 false).pattern n < 2 ^ 256 := by
        show (n % ((2 ^ 256 : Nat) : Int)).toNat < 2 ^ 256
        have h1 : n % ((2 ^ 256 : Nat) : Int) < ((2 ^ 256 : Nat) : Int) := Int.emod_lt_of_pos _ (by decide)
        have h2 : 0 ≤ n % ((2 ^ 256 : Nat) : Int) := Int.emod_nonneg _ (by decide)
        omega
      have hreq : st'.heapReq ≤ used' := Nat.le_trans hrel'.req hused
      have hmem : w'.memory.size + 32 < 2 ^ 256 := by
        have h1 := hrel'.heap.size
        have h2 := hrel'.sum
        unfold reservedMemory at h1
        unfold heapBudget at hu
        omega
      obtain rfl := mapM_one (by rw [hsz, haf]; rfl) (hargs' 0 field (by rw [haf]; rfl)) hfv
      obtain ⟨b, st2, rfl, hb, hcells, hreq2, hw2⟩ := immTail_run ht hbd hbt hpat (fun x' hx' => by
        rw [hfind] at hx'; cases hx'; exact henv) hreq
      obtain ⟨s2, w2, hx, hweq⟩ := immRest_exec hty hbody initLen creations I s' n hmem
      refine .inl ⟨b, st2, _, s2, w2, rfl, hx, hb, natBytes_size _ _, ?_, hreq2, ?_⟩
      · rw [hcells, wordBytes_eq_natBytes hpat]
      · unfold WorldRel
        rw [hw2]
        obtain ⟨a1, a2, a3, a4, a5⟩ := hweq
        obtain ⟨b1, b2, b3, b4, b5⟩ := hrel'.world
        exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5⟩
    · cases h
  · cases h

end Abi

/-! ## The init section -/

section Root

open Fe.Sonatina Fe.Sonatina.H

theorem immRoot?_some {f : HFunc} {abi e : String} (h : immRoot? f = some (abi, e)) :
    ∃ b c b' id id' t x y n z p a d t1 t2 t3 t4 t5 t6 t7 t8, prologue? f = some b ∧
      f.block? b = some ⟨id, [], [⟨[(t, t1)], .base (.call abi [])⟩, ⟨[(x, t2)], .base (.symAddr e)⟩,
        ⟨[(y, t3)], .base (.symSize e)⟩, ⟨[(n, t4), (z, t5)], .base (.ovf .uaddo (.var y) (.imm 256 32))⟩],
        .base (.br (.var z) b' c)⟩ ∧
      f.block? c = some ⟨id', [], [⟨[(p, t6)], .base (.malloc (.var n))⟩,
        ⟨[(a, t7)], .base (.cast .ptrToInt (.var p) (.int 256))⟩,
        ⟨[], .base (.evm .codeCopy [.var a, .var x, .var y])⟩, ⟨[(d, t8)], .base (.bin .add (.var a) (.var y))⟩,
        ⟨[], .base (.evm .mcopy [.var d, .var t, .imm 256 32])⟩], .base (.evmReturn (.var a) (.var n))⟩ ∧
      [t, x, y, n, z, p, a, d].Nodup := by
  unfold immRoot? at h
  obtain ⟨b, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · next hb =>
    split at h
    · next hc =>
      split at h
      · next hk =>
        cases h
        obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hnd⟩ := hk
        exact ⟨b, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, hb, hc, hnd⟩
      · cases h
    · cases h
  · cases h

variable {S : HSection} {I : ExecutionEnv} {env : HEnv} {st : H.State}

theorem step_codeCopy {a x y b off size n : Nat} (ha : evalOp env (.var a) = some (.ptr b 0))
    (hx : evalOp env (.var x) = some (.int 256 off)) (hy : evalOp env (.var y) = some (.int 256 size)) (h0 : size ≠ 0)
    (hs : size ≤ n) (hn : n < 2 ^ 256) (hb : Blk st b n) :
    stepInst S.ctx I env st (.base (.evm .codeCopy [.var a, .var x, .var y])) =
      .ok [] (st.writeBytes (.at b 0) (I.code.readWithPadding off size)) := by
  have hr := hb.range (o := 0) h0 (by omega) hn
  simp [stepInst, ha, hx, hy, H.Val.isScalar, evmH, EvmOp.arity, EvmOp.memFree, H.State.word, H.Val.word, hr]

theorem step_mcopy {d t b b' o n : Nat} {bs : ByteArray} (hd : evalOp env (.var d) = some (.ptr b o))
    (ht : evalOp env (.var t) = some (.ptr b' 0)) (hs : o + 32 ≤ n) (hn : n < 2 ^ 256) (hb : Blk st b n)
    (hb' : Blk st b' 32) (hc : st.cellsAt b' 0 32 = bs.toList.map .byte) :
    stepInst S.ctx I env st (.base (.evm .mcopy [.var d, .var t, .imm 256 32])) =
      .ok [] (st.writeBytes (.at b o) bs) := by
  have hr := hb.range (o := o) (len := 32) (by decide) hs hn
  have hr' := hb'.range (o := 0) (len := 32) (by decide) (by decide) (by decide)
  have h32 : evalOp env (.imm 256 32) = some (.int 256 32) := rfl
  simp [stepInst, hd, ht, h32, H.Val.isScalar, evmH, EvmOp.arity, EvmOp.memFree, H.State.word, H.Val.word, hr, hr',
    H.State.cells, hc, H.State.writeBytes, Function.comp_def, MByte.init]

theorem ba_toList_append (a b : ByteArray) : (a ++ b).toList = a.toList ++ b.toList := by
  have h : ∀ x : ByteArray, x.toList = x.data.toList := fun x => by
    conv_rhs => rw [← Reasoning.Theory.byteArray_toList_eq x]
  simp [h]

/-- The root's last block: it stops with the runtime code and the buffer after it. -/
theorem immRoot_ret {f : HFunc} {prev : Option Nat} {c id t x y n p a d bt off size : Nat} {t6 t7 t8 : Fe.Sonatina.Ty}
    {o : FOut} {bs : ByteArray}
    (hblk : f.block? c = some ⟨id, [], [⟨[(p, t6)], .base (.malloc (.var n))⟩,
      ⟨[(a, t7)], .base (.cast .ptrToInt (.var p) (.int 256))⟩,
      ⟨[], .base (.evm .codeCopy [.var a, .var x, .var y])⟩, ⟨[(d, t8)], .base (.bin .add (.var a) (.var y))⟩,
      ⟨[], .base (.evm .mcopy [.var d, .var t, .imm 256 32])⟩], .base (.evmReturn (.var a) (.var n))⟩)
    (hnd : [d, a, p, n, y, x, t].Nodup) (h : ExecBlocks S I f env prev c st o)
    (ht : evalOp env (.var t) = some (.ptr bt 0)) (hx : evalOp env (.var x) = some (.int 256 off))
    (hy : evalOp env (.var y) = some (.int 256 size)) (hn : evalOp env (.var n) = some (.int 256 (size + 32)))
    (hb : Blk st bt 32) (hc : st.cellsAt bt 0 32 = bs.toList.map .byte) (hbs : bs.size = 32) (h0 : size ≠ 0)
    (hs : size ≤ 2 ^ 253) (hreq : st.heapReq ≤ 2 ^ 254) :
    o = .halt (.ends (.error (.stop (I.code.readWithPadding off size ++ bs) st.world))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
    and_true] at hnd
  obtain ⟨bo, hbd, hbt⟩ := blockTail_of_blocks hblk h
  obtain ⟨s1, hb1, ⟨x1, hp1⟩, hw1, -, hlt, hbd⟩ := body_malloc hn (by unfold heapBudget align32; omega) hbd
  have hbt1 := hb.push hp1
  have hct1 : s1.cellsAt bt 0 32 = bs.toList.map .byte := (cellsAt_push hb.lt hp1).trans hc
  have hne : bt ≠ st.blocks.size := Nat.ne_of_lt hb.lt
  generalize st.blocks.size = q at *
  have hbd := body_one rfl (step_ptrToInt ev_here) hbd
  have hsz1 : (I.code.readWithPadding off size).size = size :=
    Fe.Sonatina.Check.readWithPadding_size' _ _ _
  have hlen1 : ((I.code.readWithPadding off size).toList.map MByte.byte).length = size := by
    rw [List.length_map, toList_length, hsz1]
  have hlen2 : (bs.toList.map MByte.byte).length = 32 := by rw [List.length_map, toList_length, hbs]
  have hbd := body_none rfl (step_codeCopy (b := q) (off := off) (size := size) (n := size + 32) ev_here
    (by ev hnd; exact hx) (by ev hnd; exact hy) h0 (Nat.le_add_right _ _) hlt hb1) hbd
  have hb2 := hb1.write (.at q 0) ((I.code.readWithPadding off size).toList.map .byte)
  have hbt2 := hbt1.write (.at q 0) ((I.code.readWithPadding off size).toList.map .byte)
  have hct2 := (cellsAt_write_other (n := size + 32) (o := 0) (o' := 0) (len := 32)
    (cs := (I.code.readWithPadding off size).toList.map .byte) hb1 (by rw [hlen1]; omega) hbt1.lt (.inl hne)).trans hct1
  have hc2 := cellsAt_write_same hb1 hlen1 (by omega : 0 + size ≤ size + 32)
  have hw2 : (s1.write (.at q 0) ((I.code.readWithPadding off size).toList.map .byte)).world = s1.world := rfl
  change ExecBody _ _ _ _ (s1.write (.at q 0) ((I.code.readWithPadding off size).toList.map .byte)) _ at hbd
  generalize s1.write (.at q 0) ((I.code.readWithPadding off size).toList.map .byte) = s2 at *
  have hbd := body_one rfl (step_addPtr (b := q) (n := 0) (k := size) (by ev hnd) (by ev hnd; exact hy) (by omega)) hbd
  rw [Nat.zero_add] at hbd
  have hbd := body_none rfl (step_mcopy (b := q) (b' := bt) (o := size) (n := size + 32) ev_here
    (by ev hnd; exact ht) (Nat.le_refl _) hlt hb2 hbt2 hct2) hbd
  have hc3 := cellsAt_write_same hb2 hlen2 (Nat.le_refl (size + 32))
  have hc3' := (cellsAt_write_other (o := size) (o' := 0) (len := size) (cs := bs.toList.map .byte) hb2 (by rw [hlen2])
    hb2.lt (.inr (.inl (by omega)))).trans hc2
  have hb3 := hb2.write (.at q size) (bs.toList.map .byte)
  have hw3 : (s2.write (.at q size) (bs.toList.map .byte)).world = s2.world := rfl
  change ExecBody _ _ _ _ (s2.write (.at q size) (bs.toList.map .byte)) _ at hbd
  generalize s2.write (.at q size) (bs.toList.map .byte) = s3 at *
  have hread : s3.readBytes (.at q 0) (size + 32) = some (I.code.readWithPadding off size ++ bs) := by
    refine readBytes_bytes ?_
    show s3.cellsAt q 0 (size + 32) = _
    rw [cellsAt_add, ite_eq_left hb3.lt, Nat.zero_add, hc3, hc3', ba_toList_append, List.map_append]
  have hra := hb3.range (o := 0) (len := size + 32) (by omega) (by omega) hlt
  have ha' : ∀ {v : H.Val}, evalOp (((env.insert p (.ptr q 0)).insert a (.ptr q 0)).insert d v) (.var a) =
      some (.ptr q 0) := by intro v; ev hnd
  have hn' : ∀ {v : H.Val}, evalOp (((env.insert p (.ptr q 0)).insert a (.ptr q 0)).insert d v) (.var n) =
      some (.int 256 (size + 32)) := by intro v; ev hnd; exact hn
  cases hbd
  rcases hbt with ⟨_, _, _, hc, ht, -⟩ | ⟨_, _, _, hc, ht, -⟩ | ⟨_, _, _, hc, ht, rfl⟩ | ⟨_, hc, -⟩ <;> cases hc <;>
    simp [stepTerm, ha', hn', H.Val.isScalar, H.State.word, H.Val.word, hra, hread] at ht
  subst ht
  rw [hw3, hw2, hw1]

theorem step_uaddo32 {c : H.Ctx} {y : Fe.Sonatina.Operand} {n : Nat} (hy : evalOp env y = some (.int 256 n))
    (h : n + 32 < 2 ^ 256) :
    stepInst c I env st (.base (.ovf .uaddo y (.imm 256 32))) = .ok [.int 256 (n + 32), .int 1 0] st := by
  have h32 : evalOp env (.imm 256 32) = some (.int 256 32) := rfl
  have hw : Fe.Sonatina.wrap 256 ((n : Int) + 32) = n + 32 := by
    unfold Fe.Sonatina.wrap; omega
  have hb : binVal st .add (.int 256 n) (.int 256 32) = some (.int 256 (n + 32)) := by
    simp [binVal, H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.BinOp.generic, hw]
  simp [stepInst, hy, h32, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, Fe.Sonatina.OvfOp.eval, hb]
  omega

/-- Every run of the init section's root function that `initOkImm` accepts, from a state related to the spec's, halts as
    the model's constructor ends: with a stop with the code of the runtime embed and the constructor's bytes after it, the
    worlds related; or with an exit related to the constructor's.  Never `ub`, never `exhausted`. -/
theorem initSectionImm_sim {P : Program} {M : HModule} {entry : String} {fns : List FnRec}
    (hok : initOkImm P M entry fns = true) {e : String} (he : immEmbed? M entry = some e)
    {syms : List (String × Nat × Nat)} {off size : Nat} (hsym : syms.lookup e = some (off, size)) (h0 : size ≠ 0)
    (hs : size ≤ 2 ^ 253) {I : ExecutionEnv} {w : World} {st : H.State} {out : H.Outcome}
    (hd : ExecFunc ⟨M, entry, syms⟩ I entry [] st (.halt out)) (hrel : StRel ({ structs := M.structs } : W) {} w st)
    (initLen : Nat) (hown : syms.lookup "." = some (0, initLen)) (hinit : initLen < 2 ^ 256)
    (hcode : I.code.size < 2 ^ 256) (creations : List (String × ByteArray)) :
    (∃ bs s' w' hw, out = .ends (.error (.stop (I.code.readWithPadding off size ++ bs) hw)) ∧ WorldEq w' hw ∧
        (((initEntry P (specHost initLen creations)).run {}).run).exec I w = some (.ok (.ok (bs, s'), w'))) ∨
      (∃ e', (((initEntry P (specHost initLen creations)).run {}).run).exec I w = some (.error e') ∧
        OutMatches out e') := by
  unfold initOkImm at hok
  unfold immEmbed? at he
  cases hf : M.func? entry with
  | none => simp [hf] at hok
  | some f =>
    simp only [hf, Option.bind_some] at hok he
    cases hr : immRoot? f with
    | none => simp [hr] at hok
    | some p =>
      obtain ⟨abi, e'⟩ := p
      simp only [hr, Option.map_some, Option.some.injEq] at hok he
      subst e'
      simp only [Bool.and_eq_true] at hok
      obtain ⟨_, hok⟩ := hok
      split at hok
      · next used habi =>
        have hused : used ≤ 2 ^ 254 := of_decide_eq_true hok
        obtain ⟨b, c, b', id, id', t, x, y, n, z, p, a, d, t1, t2, t3, t4, t5, t6, t7, t8, hp, hb, hc, hnd⟩ :=
          immRoot?_some hr
        have hnd := List.nodup_reverse.mpr hnd
        have hnd' : [d, a, p, n, y, x, t].Nodup := by
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hnd
          refine hnd.sublist ?_
          exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ (List.Sublist.refl _))))
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnd
        obtain ⟨e₀, env, he₀, hr0⟩ := func_mk hf hd
        obtain ⟨bo, hbd, hbt⟩ := blockTail_of_blocks hb (prologue_run hp he₀ hr0)
        rcases body_call hbd with ⟨vs, vals, s1, env1, hvs, hcall, hbv, hbd⟩ | ⟨vs, out', hvs, hcall, rfl⟩
        · simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs; subst hvs
          rcases immAbi_sim habi hcall hrel initLen hown hinit hcode creations with
              ⟨bt, st', bs, s', w', ho, hx, hb1, hbs, hcells, hreq, hw⟩ | ⟨_, _, ho, _⟩ <;> cases ho
          obtain rfl := bindVals_one hbv
          have hbd := body_one (x := .int 256 off) (st' := s1) rfl (by simp [stepInst, HSection.ctx, hsym]) hbd
          have hbd := body_one (x := .int 256 size) (st' := s1) rfl (by simp [stepInst, HSection.ctx, hsym]) hbd
          have hbd := body_two rfl (step_uaddo32 ev_here (by omega)) hbd
          cases hbd
          rcases hbt with ⟨_, _, _, hcc, ht, hbt⟩ | ⟨_, _, _, hcc, ht, -⟩ | ⟨_, _, _, hcc, ht, -⟩ | ⟨_, hcc, -⟩ <;> cases hcc <;>
            simp [stepTerm, ev_here, H.Val.isScalar, H.State.word, H.Val.word] at ht
          subst ht
          have ho := immRoot_ret (off := off) (size := size) (bt := bt) (bs := bs) hc hnd' hbt (by ev hnd) (by ev hnd)
            (by ev hnd) (by ev hnd) hb1 hcells hbs h0 hs (by omega)
          cases ho
          exact .inl ⟨bs, s', w', _, rfl, hw, hx⟩
        · simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hvs; subst hvs
          have ho := hbt.of_halt
          cases ho
          rcases immAbi_sim habi hcall hrel initLen hown hinit hcode creations with
              ⟨_, _, _, _, _, ho, _⟩ | ⟨_, e', ho, hx, hm⟩ <;> cases ho
          exact .inr ⟨e', hx, hm⟩
      · cases hok

/-- **The init section of a contract with one immutable word against `HRefinesDeployFe`**: the section `initOkImm` accepts
    refines the model's deployment of `P`: it returns the runtime code, then the word `init` sets the field to. -/
theorem initOkImm_deploy {P : Program} {M : HModule} {entry er : String} {fns : List FnRec}
    (hok : initOkImm P M entry fns = true) {e : String} (he : immEmbed? M entry = some e)
    {si sr : List (String × Nat × Nat)} {off size : Nat} (hsym : si.lookup e = some (off, size)) (h0 : size ≠ 0)
    (hs : size ≤ 2 ^ 253) {creation runtime : ByteArray}
    (hread : ∀ args, (creation ++ args).readWithPadding off size = runtime) (initLen runtimeLen : Nat)
    (hown : si.lookup "." = some (0, initLen)) (hinit : initLen < 2 ^ 256) (creations : List (String × ByteArray))
    (validArgs : ByteArray → Prop) (admits : ExecutionEnv → Prop) (hadm : ∀ I, admits I → I.code.size < 2 ^ 256) :
    HRefinesDeployFe (Object.ofModule M entry er si sr) (feModel P initLen runtimeLen creations) creation runtime
      validArgs admits := by
  intro I σ A feed args out _ hc _ _ had hd
  have hrel : StRel ({ structs := M.structs } : W) {} (World.init σ A feed).reserved
      (Fe.Sonatina.H.State.init (World.init σ A feed)) :=
    StRel.initWith M.structs σ A feed
  rcases initSectionImm_sim (I := I) hok he hsym h0 hs hd hrel initLen hown hinit (hadm I had) creations with
      ⟨bs, s', w', hw, rfl, hweq, hx⟩ | ⟨e', hx, hm⟩
  · refine ⟨_, rfl, ?_⟩
    have hm : ((feModel P initLen runtimeLen creations).init args >>= fun tail => pure (runtime ++ tail)).exec I
        (World.init σ A feed) = some (.ok (runtime ++ bs, w')) := by
      simp only [feModel, bind_assoc, Fe.M.exec_bind, exec_reserve, hx]
      simp
    rw [hm, hc, hread]
    exact .ok_stop hweq.1 hweq.2.1 hweq.2.2.2.2
  · obtain ⟨x, rfl, hxe⟩ := hm
    refine ⟨_, rfl, ?_⟩
    have hm : ((feModel P initLen runtimeLen creations).init args >>= fun tail => pure (runtime ++ tail)).exec I
        (World.init σ A feed) = some (.error e') := by
      simp only [feModel, bind_assoc, Fe.M.exec_bind, exec_reserve, hx]
    rw [hm]
    exact hxe.endsAs

end Root

end Fe.Link2
