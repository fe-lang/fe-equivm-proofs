import Fe.Sonatina.Cfg.RunFacts

/-!
# Pointer validity: a run invariant of H

Every pointer H's run holds, in an environment or in a memory cell, is into a block the run has
allocated.  `Val.Valid n v`: an integer or a constant reference always, `ptr b _` when `b < n`, an
aggregate when each field is (`n` is the number of blocks, `st.blocks.size`); `MByte.Valid n`: a pointer
fragment `frag b _ _` names a block below `n`; `MemValid st`: every cell of every block is valid at
`st.blocks.size`; `EnvValid n e`: every value of the environment is.

Nothing in H makes a pointer out of anything else: an allocation gives `ptr st.blocks.size 0` and
a state with one more block; `gep`, `obj.proj`, `bin` and the casts give a pointer into the block of an
operand, or an integer (`castVal`: an `int_to_ptr` or `bitcast` of an integer is an integer: it never
regains an origin); a load reads cells that are fragments of pointers a store wrote (`Val.cells`) or
bytes; the world operations give integers and bytes.  This file has the definitions and what memory
needs (`MemValid` of an allocation, a write, a copy; the values a load reads); `PtrValidInst.lean` is
`stepInst`, `PtrValidRun.lean` the runs, `PtrAgree.lean` the words.
-/

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina

/-! ## Values -/

mutual
/-- The value is valid among `n` blocks: a pointer is into one of them. -/
def Val.Valid (n : Nat) : Val → Prop
  | .int .. => True
  | .ptr b _ => b < n
  | .agg fs => Val.ValidAll n fs
  | .cref .. => True

/-- Each of the values is valid among `n` blocks. -/
def Val.ValidAll (n : Nat) : List Val → Prop
  | [] => True
  | v :: vs => v.Valid n ∧ Val.ValidAll n vs
end

theorem Val.ValidAll.iff {n : Nat} : ∀ {vs : List Val}, Val.ValidAll n vs ↔ ∀ v ∈ vs, v.Valid n
  | [] => by simp [Val.ValidAll]
  | v :: vs => by simp [Val.ValidAll, Val.ValidAll.iff (vs := vs)]

mutual
theorem Val.Valid.mono {n m : Nat} (h : n ≤ m) : ∀ v : Val, v.Valid n → v.Valid m
  | .int .., _ => trivial
  | .ptr _ _, hv => Nat.lt_of_lt_of_le hv h
  | .agg fs, hv => Val.ValidAll.mono h fs hv
  | .cref .., _ => trivial

theorem Val.ValidAll.mono {n m : Nat} (h : n ≤ m) : ∀ vs : List Val, Val.ValidAll n vs → Val.ValidAll m vs
  | [], _ => trivial
  | v :: vs, ⟨h1, h2⟩ => ⟨Val.Valid.mono h v h1, Val.ValidAll.mono h vs h2⟩
end

/-- A valid value is no pointer to a block that does not exist (`Val.inBlocks`). -/
theorem Val.Valid.inBlocks {n : Nat} {v : Val} (h : v.Valid n) : v.inBlocks n := by
  cases v <;> simp_all [Val.Valid, Val.inBlocks]

theorem Val.Valid.int (n bits v : Nat) : (Val.int bits v).Valid n := trivial

/-- The pointer `ptr b o` of block `b`, which exists among `n` blocks, is valid. -/
theorem Val.Valid.ptr {n b o : Nat} (h : b < n) : (Val.ptr b o).Valid n := h

/-- The environment holds valid values only. -/
def EnvValid (n : Nat) (e : HEnv) : Prop := ∀ (x : Nat) (v : Val), e[x]? = some v → v.Valid n

theorem EnvValid.mono {n m : Nat} (h : n ≤ m) {e : HEnv} (he : EnvValid n e) : EnvValid m e :=
  fun x v hx => Val.Valid.mono h v (he x v hx)

theorem EnvValid.empty (n : Nat) : EnvValid n {} := by
  intro x v h
  simp at h

theorem EnvValid.insert {n : Nat} {e : HEnv} (he : EnvValid n e) {x : Nat} {v : Val} (hv : v.Valid n) :
    EnvValid n (e.insert x v) := by
  intro y w hy
  rw [Std.TreeMap.getElem?_insert] at hy
  split at hy
  · cases hy; exact hv
  · exact he y w hy

/-- An operand's value is valid. -/
theorem evalOp_valid {n : Nat} {e : HEnv} (he : EnvValid n e) {o : Operand} {v : Val}
    (h : evalOp e o = some v) : v.Valid n := by
  cases o with
  | var id => exact he id v h
  | imm bits value =>
    simp only [evalOp, Option.some.injEq] at h
    subst h
    trivial

theorem mapM_evalOp_valid {n : Nat} {e : HEnv} (he : EnvValid n e) :
    ∀ {os : List Operand} {vs : List Val}, os.mapM (evalOp e) = some vs → ∀ v ∈ vs, v.Valid n
  | [], vs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | o :: os, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, ws, hws, rfl⟩ := h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact evalOp_valid he hv
    · exact mapM_evalOp_valid he hws w hw

theorem bindVals_valid {n : Nat} {structs : List (String × List Ty)} {e e' : HEnv}
    {dsts : List (Nat × Ty)} {vals : List Val} (he : EnvValid n e) (hv : ∀ v ∈ vals, v.Valid n)
    (h : bindVals structs e dsts vals = some e') : EnvValid n e' := by
  unfold bindVals at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    have key : ∀ (l : List ((Nat × Ty) × Val)) (e0 : HEnv), EnvValid n e0 → (∀ p ∈ l, p.2.Valid n) →
        EnvValid n (l.foldl (fun env (p : (Nat × Ty) × Val) => env.insert p.1.1 p.2) e0) := by
      intro l
      induction l with
      | nil => intro e0 h0 _; exact h0
      | cons p l ih =>
        intro e0 h0 hl
        exact ih _ (h0.insert (hl p (List.mem_cons_self ..))) fun q hq => hl q (List.mem_cons_of_mem _ hq)
    exact key _ e he fun p hp => hv p.2 (List.of_mem_zip hp).2
  · cases h

/-! ## Cells -/

/-- A cell is valid among `n` blocks: a pointer fragment names one of them. -/
def MByte.Valid (n : Nat) : MByte → Prop
  | .frag b _ _ => b < n
  | _ => True

theorem MByte.Valid.mono {n m : Nat} (h : n ≤ m) {c : MByte} (hc : c.Valid n) : c.Valid m := by
  cases c <;> simp_all [MByte.Valid] <;> omega

theorem MByte.Valid.init {n : Nat} {c : MByte} (h : c.Valid n) : c.init.Valid n := by
  cases c <;> simp_all [MByte.init, MByte.Valid]

theorem MByte.Valid.byte (n : Nat) (x : UInt8) : (MByte.byte x).Valid n := trivial
theorem MByte.Valid.unw (n : Nat) (x : UInt8) : (MByte.unw x).Valid n := trivial
theorem MByte.Valid.poison (n : Nat) : MByte.poison.Valid n := trivial

mutual
/-- The cells a valid value is stored as are valid. -/
theorem Val.cells_valid {n : Nat} : ∀ v : Val, v.Valid n → ∀ c ∈ v.cells, c.Valid n
  | .int _ x, _ => by
    intro c hc
    simp only [Val.cells, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial
  | .ptr b o, h => by
    intro c hc
    simp only [Val.cells, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    exact h
  | .agg fs, h => Val.cellsAll_valid fs h
  | .cref .., _ => by simp [Val.cells]

theorem Val.cellsAll_valid {n : Nat} : ∀ vs : List Val, Val.ValidAll n vs → ∀ c ∈ Val.cellsAll vs, c.Valid n
  | [], _ => by simp [Val.cellsAll]
  | v :: vs, ⟨h1, h2⟩ => by
    intro c hc
    simp only [Val.cellsAll, List.mem_append] at hc
    rcases hc with hc | hc
    · exact Val.cells_valid v h1 c hc
    · exact Val.cellsAll_valid vs h2 c hc
end

/-- The pointer a run of fragments is, is into a block, if its cells are valid. -/
theorem fragsOf_valid {n : Nat} {cs : List MByte} (h : ∀ c ∈ cs, c.Valid n) {b o : Nat}
    (hf : fragsOf cs = some (b, o)) : b < n := by
  unfold fragsOf at hf
  match cs, hf, h with
  | .frag b' o' i :: rest, hf, h =>
    simp only at hf
    split at hf
    · simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact h _ (List.mem_cons_self ..)
    · cases hf
  | .byte _ :: _, hf, _ => cases hf
  | .unw _ :: _, hf, _ => cases hf
  | .poison :: _, hf, _ => cases hf
  | [], hf, _ => cases hf

/-! ## Memory -/

/-- Every cell of every block is valid among the state's blocks. -/
def MemValid (st : State) : Prop :=
  ∀ (b : Nat) (blk : MemBlock), st.blocks[b]? = some blk → ∀ c ∈ blk.bytes, c.Valid st.blocks.size

theorem getD_valid {n : Nat} {arr : Array MByte} (h : ∀ c ∈ arr, c.Valid n) (i : Nat) :
    (arr.getD i (.byte 0)).Valid n := by
  by_cases hi : i < arr.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact h _ (Array.getElem_mem hi)
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
    trivial

theorem MemValid.cellsAt {st : State} (h : MemValid st) (b o len : Nat) :
    ∀ c ∈ st.cellsAt b o len, c.Valid st.blocks.size := by
  intro c hc
  unfold State.cellsAt at hc
  cases hb : st.blocks[b]? with
  | none => rw [hb] at hc; simp at hc
  | some blk =>
    rw [hb] at hc
    simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨i, -, rfl⟩ := hc
    exact getD_valid (h b blk hb) _

theorem MemValid.cells {st : State} (h : MemValid st) (r : Range) (len : Nat) :
    ∀ c ∈ st.cells r len, c.Valid st.blocks.size := by
  cases r with
  | empty => simp [State.cells]
  | «at» b o => exact h.cellsAt b o len

/-- Nothing about the world, the budget or the heap counter touches the cells. -/
theorem MemValid.world {st : State} (h : MemValid st) (w : World) : MemValid { st with world := w } :=
  fun b blk hb c hc => h b blk hb c hc

theorem MemValid.heapReq {st : State} (h : MemValid st) (k : Nat) : MemValid { st with heapReq := k } :=
  fun b blk hb c hc => h b blk hb c hc

theorem MemValid.alloc {st : State} (h : MemValid st) (k : BlockKind) (n a : Nat) (fresh : List UInt8) :
    MemValid (st.alloc k n a fresh) := by
  intro b blk hb c hc
  have hsz : (st.alloc k n a fresh).blocks.size = st.blocks.size + 1 := by simp [State.alloc]
  rw [hsz]
  rw [alloc_get?] at hb
  split at hb
  · simp only [Option.some.injEq] at hb
    subst hb
    simp only [List.mem_toArray, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial
  · exact MByte.Valid.mono (Nat.le_succ _) (h b blk hb c hc)

theorem MemValid.allocObj {st : State} (h : MemValid st) (n a : Nat) (fresh : List UInt8) :
    MemValid (st.allocObj n a fresh) := by
  intro b blk hb c hc
  have hsz : (st.allocObj n a fresh).blocks.size = st.blocks.size + 1 := allocObj_size st n a fresh
  rw [hsz]
  rw [allocObj_get?] at hb
  split at hb
  · simp only [Option.some.injEq] at hb
    subst hb
    simp only [List.mem_toArray, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial
  · exact MByte.Valid.mono (Nat.le_succ _) (h b blk hb c hc)

theorem mem_foldl_set_valid {n : Nat} (o : Nat) (cs : List MByte) (hcs : ∀ c ∈ cs, c.Valid n) :
    ∀ (k : Nat) (arr : Array MByte), (∀ c ∈ arr, c.Valid n) →
      ∀ c ∈ (cs.zipIdx k).foldl (fun a (x, j) => a.set! (o + j) x) arr, c.Valid n := by
  induction cs with
  | nil => intro k arr harr c hc; exact harr c hc
  | cons x cs ih =>
    intro k arr harr c hc
    rw [List.zipIdx_cons, List.foldl_cons] at hc
    refine ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) (k + 1) _ ?_ c hc
    intro d hd
    have := Array.mem_or_eq_of_mem_setIfInBounds (by simpa using hd : d ∈ arr.setIfInBounds (o + k) x)
    rcases this with hd | rfl
    · exact harr d hd
    · exact hcs _ (List.mem_cons_self ..)

/-- A write of valid cells keeps the memory valid. -/
theorem MemValid.write {st : State} (h : MemValid st) (r : Range) {cs : List MByte}
    (hcs : ∀ c ∈ cs, c.Valid st.blocks.size) : MemValid (st.write r cs) := by
  cases r with
  | empty => exact h
  | «at» b o =>
    intro b' blk hb c hc
    have hsz : (st.write (.at b o) cs).blocks.size = st.blocks.size := write_blocks_size st b o cs
    rw [hsz]
    rw [write_blocks_get?] at hb
    cases hb' : st.blocks[b']? with
    | none => rw [hb'] at hb; cases hb
    | some blk0 =>
      rw [hb'] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      split at hb
      · subst hb
        exact mem_foldl_set_valid o cs hcs 0 blk0.bytes (h b' blk0 hb') c hc
      · subst hb
        exact h b' blk0 hb' c hc

theorem MemValid.writeBytes {st : State} (h : MemValid st) (r : Range) (bs : ByteArray) :
    MemValid (st.writeBytes r bs) := by
  refine h.write r fun c hc => ?_
  simp only [List.mem_map] at hc
  obtain ⟨_, _, rfl⟩ := hc
  trivial

/-! ## What a load reads -/

theorem State.load_valid {st : State} (h : MemValid st) {b o : Nat} {ty : Ty} {v : Val}
    (hl : st.load b o ty = some v) : v.Valid st.blocks.size := by
  have hcs := h.cellsAt b o 32
  unfold State.load at hl
  generalize st.cellsAt b o 32 = cs at hl hcs
  simp only at hl
  cases hm : cs.mapM (fun c : MByte => c.val? st.addrOf) with
  | none => rw [hm] at hl; cases hl
  | some bs =>
    rw [hm] at hl
    simp only at hl
    cases hf : fragsOf cs with
    | none =>
      rw [hf] at hl
      split at hl <;> first
        | (split at hl <;> simp_all <;> (subst hl; trivial))
        | (simp_all <;> (subst hl; trivial))
    | some bo =>
      obtain ⟨b', o'⟩ := bo
      rw [hf] at hl
      have hb' := fragsOf_valid hcs hf
      split at hl <;> first
        | (split at hl <;> simp_all <;> (subst hl; first | trivial | exact hb'))
        | (simp_all <;> (subst hl; first | trivial | exact hb'))

end Fe.Sonatina.H
