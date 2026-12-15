import Fe.Sonatina.Link2.HeapSteps
import Fe.Sonatina.Link2.HeapVariants
import Fe.Sonatina.Link2.Templates
import Fe.Sonatina.Link2.EventsLog

/-!
# The memory builtins against U's heap instructions

`heapInst` pairs a builtin of raw memory with the U instruction that carries it and its operands in the builtin's order.
`heap1_rel` is the rule of all of them: where the facts prove the instruction's access (`stepU`), the builtin gives the
value the instruction gives, in a world and a ghost world that still relate, and the facts after it hold.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HEnv HSection IRes BOut stepInst bindVals evalOp evmH MByte align32 heapBudget)

/-! ## Words -/

/-- The spec's word `n` against a U value: that integer, or the pointer to the byte at the address `n`. -/
def WordRel (G : W) (n : Nat) : Fe.Sonatina.H.Val → Prop
  | .int b x => b = 256 ∧ x = n ∧ n < 2 ^ 256
  | .ptr b o => ∃ e ∈ G.heap, e.block = b ∧ o ≤ e.len ∧ n = e.addr + o
  | _ => False

theorem WordRel.scalar {G : W} {n : Nat} {h : Fe.Sonatina.H.Val} (hw : WordRel G n h) : h.isScalar = true := by
  cases h <;> simp_all [WordRel, Fe.Sonatina.H.Val.isScalar]

/-- The operands, each against its word; only a flagged one may be a pointer. -/
def OpsRel (G : W) (env : HEnv) : List Nat → List (Fe.Sonatina.Operand × Bool) → Prop
  | [], [] => True
  | n :: ns, (o, p) :: os =>
    (∃ h, evalOp env o = some h ∧ WordRel G n h ∧ (p = false → h = .int 256 n)) ∧ OpsRel G env ns os
  | _, _ => False

/-- The arguments are held as the operands, each an integer of 256 bits, or where its flag allows a pointer. -/
def opsOk (r : FnRec) (a : Abs) : List Fe.IR.Operand → List (Fe.Sonatina.Operand × Bool) → Bool
  | [], [] => true
  | x :: xs, (o, p) :: os =>
    (match a.cls x.value with
      | some (.word 256 _) => true
      | some .memWord => p
      | _ => false) && valIs r x.value (some o) && opsOk r a xs os
  | _, _ => false

private theorem pattern_256 (sg : Bool) (n : Int) : (IntTy.mk 256 sg).pattern n = (n % (wordMod : Int)).toNat := rfl

theorem word_rel {G : W} {s : InterpState} {sg : Bool} {x : Value} {h : Fe.Sonatina.H.Val}
    (hr : ValRel G s (.word 256 sg) x (some h)) : ∃ n, wordVal? x = some n ∧ h = .int 256 n ∧ n < 2 ^ 256 := by
  cases x <;> cases h <;> simp only [ValRel] at hr
  · obtain ⟨rfl, rfl, -, -⟩ := hr
    refine ⟨_, rfl, by rw [pattern_256], ?_⟩
    unfold wordMod
    omega
  · omega

theorem memWord_ptr {G : W} {s : InterpState} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel G s .memWord x h) : ∃ n v, x = .ptr n ∧ h = some v ∧ WordRel G n v := by
  cases h with
  | none => cases x with
    | ref r => cases r <;> simp [ValRel] at hr
    | _ => simp [ValRel] at hr
  | some v => cases x with
    | ref r => cases r <;> cases v <;> simp [ValRel] at hr
    | ptr n => cases v with
      | ptr b o => exact ⟨n, _, rfl, rfl, hr⟩
      | _ => simp [ValRel] at hr
    | _ => cases v <;> simp [ValRel] at hr

theorem memWord_rel {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {x : Value}
    {h : Fe.Sonatina.H.Val} (_ : StRel G s w st) (hr : ValRel G s .memWord x (some h)) :
    ∃ n, wordVal? x = some n ∧ WordRel G n h := by
  obtain ⟨n, v, rfl, hv, hw⟩ := memWord_ptr hr
  cases hv
  exact ⟨n, rfl, hw⟩

theorem opsOk_rel {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} {w : World} {st : Fe.Sonatina.H.State} (hinv : Inv G s base P b r fr env a)
    (hrel : StRel G s w st) : ∀ {xs : List Fe.IR.Operand} {os : List (Fe.Sonatina.Operand × Bool)},
    opsOk r a xs os = true → ∃ vs ws, (xs.mapM (fun o => fr.value o.value) : InterpM Env World (List Value)) = pure vs ∧
      vs.length = xs.length ∧ vs.mapM wordVal? = some ws ∧ OpsRel G env ws os
  | [], [], _ => ⟨[], [], rfl, rfl, rfl, trivial⟩
  | x :: xs, (o, p) :: os, h => by
    simp only [opsOk, Bool.and_eq_true] at h
    obtain ⟨⟨hc, hv⟩, hos⟩ := h
    obtain ⟨vs, ws, h1, hl, h2, h3⟩ := opsOk_rel hinv hrel hos
    have hv := valIs_eq hv
    have key : ∃ v n h, fr.env[x.value]? = some (some v) ∧ wordVal? v = some n ∧ evalOp env o = some h ∧
        WordRel G n h ∧ (p = false → h = .int 256 n) := by
      split at hc
      · next sg hcls =>
        obtain ⟨v, hfr, hr⟩ := hinv.vals _ _ hcls
        rw [hv, Option.bind_some] at hr
        cases he : evalOp env o with
        | none => rw [he] at hr; cases v <;> simp [ValRel] at hr
        | some h =>
          rw [he] at hr
          obtain ⟨n, hn, rfl, hlt⟩ := word_rel hr
          exact ⟨v, n, _, hfr, hn, rfl, ⟨rfl, rfl, hlt⟩, fun _ => rfl⟩
      · next hcls =>
        obtain ⟨v, hfr, hr⟩ := hinv.vals _ _ hcls
        rw [hv, Option.bind_some] at hr
        cases he : evalOp env o with
        | none => rw [he] at hr; cases v <;> simp [ValRel] at hr
        | some h =>
          rw [he] at hr
          obtain ⟨n, hn, hw⟩ := memWord_rel hrel hr
          exact ⟨v, n, _, hfr, hn, rfl, hw, fun hp => by simp [hp] at hc⟩
      · cases hc
    obtain ⟨v, n, h, hfr, hn, he, hw, hp⟩ := key
    refine ⟨v :: vs, n :: ws, ?_, by simp [hl], ?_, ⟨h, he, hw, hp⟩, h3⟩
    · simp only [List.mapM_cons, Frame.value, hfr, pure_bind]
      simp only [Frame.value] at h1
      rw [h1]
      rfl
    · simp [List.mapM_cons, hn, h2]
  | [], _ :: _, h | _ :: _, [], h => by simp [opsOk] at h

/-! ## Accesses the facts prove -/

section Facts

variable {β : List Nat} {F F' : AbsU} {G : W} {env : HEnv} {s : InterpState} {w : World} {hs : Fe.Sonatina.H.State}

theorem HFacts.range {p : Fe.Sonatina.Operand} {h : Fe.Sonatina.H.Val} {addr n a len o : Nat} {wr : List (Nat × Nat)}
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hp : Fe.Sonatina.H.evalOp env p = some h)
    (hw : WordRel G addr h)
    (hr : F.range (F.op p) n = some (a, len, wr, o)) :
    ∃ b, h = .ptr b o ∧ β[a]? = some b ∧ F.blks[a]? = some (.heap len wr) ∧ Access G h addr n ∧
      ∀ r ∈ wr, ∀ i, r.1 ≤ i → i < r.2 → Written G b i := by
  unfold AbsU.range at hr
  split at hr
  · next a' o' hop =>
    split at hr
    · next len' wr' hB =>
      split at hr
      · next hle =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
        have ha := hf.evalOp hp
        rw [hop] at ha
        cases h with
        | ptr b o =>
          simp only [AHolds] at ha
          obtain ⟨hβ, rfl⟩ := ha
          obtain ⟨⟨e, he, rfl, rfl⟩, hwr⟩ := hf.op hB hβ
          obtain ⟨e', he', hb, -, rfl⟩ := hw
          rw [hrel.heap.eq_of_block he' he hb]
          exact ⟨_, rfl, hβ, hB, .inr ⟨e, he, _, rfl, rfl, hle⟩, hwr⟩
        | _ => simp [AHolds] at ha
      · cases hr
    · cases hr
  · cases hr

theorem HFacts.reads {p : Fe.Sonatina.Operand} {h : Fe.Sonatina.H.Val} {addr n : Nat} (hf : HFacts β F G env hs)
    (hrel : StRel G s w hs) (hp : Fe.Sonatina.H.evalOp env p = some h) (hw : WordRel G addr h)
    (hr : F.reads (F.op p) n = true) :
    Access G h addr n ∧ ∀ b o, h = .ptr b o → ∀ j < n, Written G b (o + j) := by
  simp only [AbsU.reads, Bool.or_eq_true, beq_iff_eq] at hr
  rcases hr with rfl | hr
  · exact ⟨.inl rfl, fun _ _ _ _ hj => by omega⟩
  · split at hr
    · next a len wr o hrng =>
      obtain ⟨b, rfl, -, -, hacc, hwr⟩ := hf.range hrel hp hw hrng
      refine ⟨hacc, fun b' o' hb j hj => ?_⟩
      cases hb
      exact covers_sound hwr hr _ (by omega) (by omega)
    · cases hr

/-- A write the facts prove, in both states. -/
theorem HFacts.write {p : Fe.Sonatina.Operand} {h : Fe.Sonatina.H.Val} {addr : Nat} {bs : ByteArray}
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hp : Fe.Sonatina.H.evalOp env p = some h)
    (hw : WordRel G addr h)
    (hr : F.write (F.op p) bs.size = some F') :
    ∃ r G', hs.range h bs.size = some r ∧ G ≤ G' ∧ G'.objs = G.objs ∧ G'.spent = G.spent ∧
      StRel G' s (memPut w addr bs) (hs.writeBytes r bs) ∧ HFacts β F' G' env (hs.writeBytes r bs) := by
  unfold AbsU.write at hr
  split at hr
  · next h0 =>
    cases hr
    obtain ⟨r, G', h1, h2, h3, h4, h5, h6, -⟩ := hrel.writeRange (p := h) (addr := addr) (bs := bs) (.inl h0)
    refine ⟨r, G', h1, h2, h3, h4, h5, ?_⟩
    rw [h6 h0]
    exact hf.mono h2 (Nat.le_refl _) fun _ _ => rfl
  · next h0 =>
    simp only [Option.map_eq_some_iff, Prod.exists] at hr
    obtain ⟨a, len, wr, o, hrng, rfl⟩ := hr
    obtain ⟨b, rfl, hβ, hB, hacc, -⟩ := hf.range hrel hp hw hrng
    obtain ⟨r, G', h1, h2, h3, h4, h5, -, h7⟩ := hrel.writeRange hacc
    obtain ⟨rfl, hwr⟩ := h7 b o rfl h0
    exact ⟨_, G', h1, h2, h3, h4, h5, hf.heapWrite h2 hB hβ hwr⟩

/-- A length the facts know. -/
theorem HFacts.word {p : Fe.Sonatina.Operand} {n k : Nat} (hf : HFacts β F G env hs)
    (hp : Fe.Sonatina.H.evalOp env p = some (.int 256 n)) (hk : (F.op p).word? = some k) : k = n := by
  have ha := hf.evalOp hp
  cases hop : F.op p <;> rw [hop] at ha hk <;> simp only [AVal.word?, reduceCtorEq, Option.some.injEq] at hk
  simp only [AHolds] at ha
  omega

end Facts

/-! ## The instructions -/

/-- The U instruction that carries the builtin, as its operands in the builtin's order, flagged where the builtin takes
    an address. -/
def heapInst : Fe.IR.Builtin → HInst → Option (List (Fe.Sonatina.Operand × Bool))
  | .Mstore, .base (.mstore p x (.int 256)) => some [(p, true), (x, false)]
  | .Mstore8, .base (.evm .mstore8 [p, x]) => some [(p, true), (x, false)]
  | .ZeroMem, .base (.memzero p n) => some [(p, true), (n, false)]
  | .Mcopy, .base (.evm .mcopy [d, p, n]) => some [(d, true), (p, true), (n, false)]
  | .CallDataCopy, .base (.evm .calldataCopy [d, p, n]) => some [(d, true), (p, false), (n, false)]
  | .CodeCopy, .base (.evm .codeCopy [d, p, n]) => some [(d, true), (p, false), (n, false)]
  | .ReturnDataCopy, .base (.evm .returnDataCopy [d, p, n]) => some [(d, true), (p, false), (n, false)]
  | .Mload, .base (.mload p (.int 256)) => some [(p, true)]
  | .Keccak256, .base (.evm .keccak256 [p, n]) => some [(p, true), (n, false)]
  | .PtrOffsetBytes, .base (.bin .add p n) => some [(p, true), (n, false)]
  | bn, .base (.evm (.log k) (p :: n :: ts)) =>
    if logOf ts.length = some bn ∧ k = ts.length then some ((p, true) :: (n, false) :: ts.map (·, false)) else none
  | _, _ => none

/-- The class of the builtin's value, if its result type is the one whose values are of that class. -/
def heapRes (P : Program) : Fe.IR.Builtin → TypeId → Option Class
  | .Mload, res | .Keccak256, res => if isIntTy P res 256 false then some (.word 256 false) else none
  | .PtrOffsetBytes, res => if isPtrTy P res then some .memWord else none
  | _, _ => some .erased

/-- What a rule asks beyond the instruction's access: an offset stays in its block. -/
def heapSide (F : AbsU) : HInst → Bool
  | .base (.bin .add p n) => match (F.op n).word? with
    | some k => (F.range (F.op p) k).isSome
    | none => false
  | _ => true

/-- The results of an instruction bound: nothing for a value U does not hold, else the value. -/
def Binds (G : W) (s : InterpState) (c : Class) (x : Value) (dsts : List (Nat × Fe.Sonatina.Ty)) (env env' : HEnv) :
    Prop :=
  (dsts = [] ∧ env' = env ∧ c = .erased) ∨
    ∃ z ty h, dsts = [(z, ty)] ∧ env' = env.insert z h ∧ ValRel G s c x (some h)

/-- An instruction's run against a builtin's. -/
def InstRel (R : Except (Exit World) (Value × World) → Prop) (β : List Nat) (F' : AbsU) (G : W) (s : InterpState)
    (c : Class) (dsts : List (Nat × Fe.Sonatina.Ty)) (env : HEnv) : BOut → Prop
  | .cont env' hs' => ∃ x w' G', R (.ok (x, w')) ∧ G ≤ G' ∧ G'.objs = G.objs ∧ G'.spent = G.spent ∧
      StRel G' s w' hs' ∧ HFacts β F' G' env' hs' ∧ Binds G' s c x dsts env env'
  | .halt out => ∃ e, R (.error e) ∧ OutMatches out e

theorem InstRun.of_ok {S : HSection} {I : ExecutionEnv} {env : HEnv} {hs hs' : Fe.Sonatina.H.State} {i : HStmt}
    {o : BOut} {vals : List Fe.Sonatina.H.Val} (hi : stepInst S.ctx I env hs i.inst = .ok vals hs')
    (h : InstRun S I env hs i o) :
    ∃ env', o = .cont env' hs' ∧ bindVals S.module.structs env i.dsts vals = some env' := by
  cases h with
  | step hi' hb => rw [hi] at hi'; cases hi'; exact ⟨_, rfl, hb⟩
  | exit hi' | ub hi' => rw [hi] at hi'; cases hi'
  | alloca hi' | objAlloc hi' | malloc hi' | exhausted hi' => rw [hi'] at hi; simp [stepInst] at hi

theorem InstRun.of_exit {S : HSection} {I : ExecutionEnv} {env : HEnv} {hs : Fe.Sonatina.H.State} {i : HStmt}
    {o : BOut} {e : Exit World} (hi : stepInst S.ctx I env hs i.inst = .exit e) (h : InstRun S I env hs i o) :
    o = .halt (.ends (.error e)) := by
  cases h with
  | step hi' hb => rw [hi] at hi'; cases hi'
  | exit hi' => rw [hi] at hi'; cases hi'; rfl
  | ub hi' => rw [hi] at hi'; cases hi'
  | alloca hi' | objAlloc hi' | malloc hi' | exhausted hi' => rw [hi'] at hi; simp [stepInst] at hi

theorem bindVals_none {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    {dsts : List (Nat × Fe.Sonatina.Ty)} (h : bindVals structs env dsts [] = some env') : dsts = [] ∧ env' = env := by
  unfold bindVals at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.length_nil, List.length_eq_zero_iff] at hc
    obtain ⟨rfl, -⟩ := hc
    simp at h
    exact ⟨rfl, h.symm⟩
  · cases h

theorem bindVals_single {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv} {v : Fe.Sonatina.H.Val}
    {dsts : List (Nat × Fe.Sonatina.Ty)} (h : bindVals structs env dsts [v] = some env') :
    ∃ z ty, dsts = [(z, ty)] ∧ env' = env.insert z v := by
  have hl : dsts.length = 1 := by
    unfold bindVals at h
    split at h
    · next hc => simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1
    · cases h
  obtain ⟨⟨z, ty⟩, rfl⟩ := List.length_eq_one_iff.mp hl
  exact ⟨z, ty, rfl, bindVals_one_insert h⟩

section Rules

variable {P : Program} {ps : Array TypeId} {args : Array Value} {res : TypeId} {tyArgs : Array TypeId}
  {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection}
  {β : List Nat} {F F' : AbsU} {G : W} {env : HEnv} {s : InterpState} {w : World} {hs : Fe.Sonatina.H.State}
  {i : HStmt} {o : BOut}

/-- A write: `R` gives unit and `bs` put at the address, the instruction the same bytes at its pointer. -/
private theorem write_rel {R : Except (Exit World) (Value × World) → Prop} {p : Fe.Sonatina.Operand}
    {h : Fe.Sonatina.H.Val} {addr : Nat} {bs : ByteArray} {c : Class} (hc : c = .erased)
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hp : evalOp env p = some h) (hw : WordRel G addr h)
    (hF : F.write (F.op p) bs.size = some F') (hR : R (.ok (unitValue, memPut w addr bs)))
    (hi : ∀ r, hs.range h bs.size = some r → stepInst S.ctx I env hs i.inst = .ok [] (hs.writeBytes r bs))
    (hrun : InstRun S I env hs i o) : InstRel R β F' G s c i.dsts env o := by
  obtain ⟨r, G', h1, h2, h3, h4, h5, h6⟩ := hf.write hrel hp hw hF
  obtain ⟨env', rfl, hb⟩ := hrun.of_ok (hi r h1)
  obtain ⟨hd, rfl⟩ := bindVals_none hb
  exact ⟨_, _, G', hR, h2, h3, h4, h5, h6, .inl ⟨hd, rfl, hc⟩⟩

private theorem eq_of_size_zero {a b : ByteArray} (ha : a.size = 0) (hb : b.size = 0) : a = b :=
  ByteArray.ext ((Array.eq_empty_of_size_eq_zero ha).trans (Array.eq_empty_of_size_eq_zero hb).symm)

private theorem word_val {m : Nat} (h : m < 2 ^ 256) :
    ValRel G s (.word 256 false) (.int (m : Nat)) (some (.int 256 m)) := by
  simp only [ValRel, true_and]
  refine ⟨?_, by decide, ?_⟩
  · rw [pattern_256]; unfold wordMod; omega
  · simp only [IntTy.fits, IntTy.min, IntTy.max, Bool.false_eq_true, ite_false, decide_eq_true_eq]
    omega

theorem int_scalar (n : Nat) : (Fe.Sonatina.H.Val.int 256 n).isScalar = true := rfl

private theorem word_int (n : Nat) : hs.word (.int 256 n) = n := rfl

/-- The facts after a write of known length, from `stepU`'s answer. -/
private theorem writeV_size {p x : Fe.Sonatina.Operand} {n k : Nat} {bs : ByteArray} (hf : HFacts β F G env hs)
    (hx : evalOp env x = some (.int 256 n)) (hsz : bs.size = n)
    (hF : (F.writeV (F.op p) (F.op x)).map (·, 0) = some (F', k)) : F.write (F.op p) bs.size = some F' := by
  simp only [AbsU.writeV, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq] at hF
  obtain ⟨F'', ⟨m, hm, h1⟩, rfl, -⟩ := hF
  rw [hsz, ← hf.word hx hm]
  exact h1

/-- `mstore` against any step that puts the word's bytes. -/
theorem mstore_put {R : Except (Exit World) (Value × World) → Prop} {p x : Fe.Sonatina.Operand} {addr n k : Nat}
    {h : Fe.Sonatina.H.Val} (hinst : i.inst = .base (.mstore p x (.int 256)))
    (hR : R (.ok (unitValue, memPut w addr (natBytes n 32))))
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hp : evalOp env p = some h) (hw : WordRel G addr h)
    (hx : evalOp env x = some (.int 256 n)) (hn : n < 2 ^ 256) (hF : stepU S.module.structs F i = some (F', k))
    (hrun : InstRun S I env hs i o) :
    InstRel R β F' G s .erased i.dsts env o := by
  have hsz := natBytes_size n 32
  have hF' : F.write (F.op p) (natBytes n 32).size = some F' := by
    rw [hsz]
    simp only [stepU, hinst, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.mk.injEq] at hF
    obtain ⟨-, F'', h1, rfl, -⟩ := hF
    exact h1
  refine write_rel rfl hf hrel hp hw hF' hR (fun r hr => ?_) hrun
  rw [hsz] at hr
  have hcells : (Fe.Sonatina.H.Val.int 256 n).cells = (natBytes n 32).toList.map MByte.byte := by
    simp [Fe.Sonatina.H.Val.cells, wordBytes_eq_natBytes hn]
  have hty : Fe.Sonatina.H.Ty.value (.int 256) = true := by decide
  simp only [hinst, stepInst, hp, hx, hw.scalar, hr, hty, Fe.Sonatina.H.Val.fits, hn, beq_self_eq_true, decide_true,
    Bool.and_self, ite_true, Fe.Sonatina.H.State.writeBytes, hcells]

theorem mstore_rel {p x : Fe.Sonatina.Operand} {addr n k : Nat} {h : Fe.Sonatina.H.Val}
    (hinst : i.inst = .base (.mstore p x (.int 256))) (hargs : WordArgs P ps args [addr, n])
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hp : evalOp env p = some h) (hw : WordRel G addr h)
    (hx : evalOp env x = some (.int 256 n)) (hn : n < 2 ^ 256) (hF : stepU S.module.structs F i = some (F', k))
    (hrun : InstRun S I env hs i o) :
    InstRel (BuiltinRuns P regionLen creations .Mstore ps res tyArgs args I s w) β F' G s .erased i.dsts env o :=
  mstore_put hinst (exec_mstore hargs) hf hrel hp hw hx hn hF hrun

theorem zeroMem_rel {p x : Fe.Sonatina.Operand} {addr n k : Nat} {h : Fe.Sonatina.H.Val}
    (hinst : i.inst = .base (.memzero p x)) (hargs : WordArgs P ps args [addr, n])
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hp : evalOp env p = some h) (hw : WordRel G addr h)
    (hx : evalOp env x = some (.int 256 n)) (hF : stepU S.module.structs F i = some (F', k))
    (hrun : InstRun S I env hs i o) :
    InstRel (BuiltinRuns P regionLen creations .ZeroMem ps res tyArgs args I s w) β F' G s .erased i.dsts env o := by
  have hsz : (⟨Array.replicate n 0⟩ : ByteArray).size = n := by simp [ByteArray.size]
  simp only [stepU, hinst] at hF
  refine write_rel rfl hf hrel hp hw (writeV_size hf hx hsz hF) (exec_zeroMem hargs) (fun r hr => ?_) hrun
  rw [hsz] at hr
  simp only [hinst, stepInst, hp, hx, hw.scalar, int_scalar, word_int, hr, ite_true]

theorem mstore8_rel {p x : Fe.Sonatina.Operand} {addr n k : Nat} {h : Fe.Sonatina.H.Val}
    (hinst : i.inst = .base (.evm .mstore8 [p, x])) (hargs : WordArgs P ps args [addr, n])
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hp : evalOp env p = some h) (hw : WordRel G addr h)
    (hx : evalOp env x = some (.int 256 n)) (hF : stepU S.module.structs F i = some (F', k))
    (hrun : InstRun S I env hs i o) :
    InstRel (BuiltinRuns P regionLen creations .Mstore8 ps res tyArgs args I s w) β F' G s .erased i.dsts env o := by
  have hsz := natBytes_size n 1
  have hF' : F.write (F.op p) (natBytes n 1).size = some F' := by
    rw [hsz]
    simp only [stepU, hinst, touchesHeap, ite_true, List.map_cons, List.map_nil, evmU, Option.map_eq_some_iff,
      Prod.mk.injEq] at hF
    obtain ⟨F'', h1, rfl, -⟩ := hF
    exact h1
  refine write_rel rfl hf hrel hp hw hF' (exec_mstore8 hargs) (fun r hr => ?_) hrun
  rw [hsz] at hr
  have hb : natBytes n 1 = ⟨#[UInt8.ofNat n]⟩ := by
    have : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
      apply UInt8.toNat_inj.mp; simp
    simp [natBytes, this]
  simp [hinst, stepInst, hp, hx, hw.scalar, int_scalar, word_int, hr, evmH, Fe.Sonatina.EvmOp.arity,
    Fe.Sonatina.EvmOp.memFree, hb]

/-- The copies from outside memory: calldata and code. -/
theorem outCopy_rel {d p x : Fe.Sonatina.Operand} {addr q n k : Nat} {h : Fe.Sonatina.H.Val}
    {bn : Fe.IR.Builtin} {op : Fe.Sonatina.EvmOp} {src : ByteArray}
    (hop : (bn = .CallDataCopy ∧ op = .calldataCopy ∧ src = I.calldata) ∨
      (bn = .CodeCopy ∧ op = .codeCopy ∧ src = I.code))
    (hinst : i.inst = .base (.evm op [d, p, x])) (hargs : WordArgs P ps args [addr, q, n])
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hd : evalOp env d = some h) (hw : WordRel G addr h)
    (hp : evalOp env p = some (.int 256 q)) (hx : evalOp env x = some (.int 256 n))
    (hF : stepU S.module.structs F i = some (F', k)) (hrun : InstRun S I env hs i o) :
    InstRel (BuiltinRuns P regionLen creations bn ps res tyArgs args I s w) β F' G s .erased i.dsts env o := by
  have hsz := Fe.Sonatina.H.readWithPadding_size src q n
  have hF' : F.write (F.op d) (src.readWithPadding q n).size = some F' := by
    refine writeV_size (k := k) hf hx hsz ?_
    rcases hop with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;>
      simpa only [stepU, hinst, touchesHeap, ite_true, List.map_cons, List.map_nil, evmU] using hF
  rcases hop with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine write_rel rfl hf hrel hd hw hF' (exec_callDataCopy hargs) (fun r hr => ?_) hrun
    rw [hsz] at hr
    simp [hinst, stepInst, hp, hd, hx, hw.scalar, int_scalar, word_int, hr, evmH, Fe.Sonatina.EvmOp.arity,
      Fe.Sonatina.EvmOp.memFree]
  · refine write_rel rfl hf hrel hd hw hF' (exec_codeCopy hargs) (fun r hr => ?_) hrun
    rw [hsz] at hr
    simp [hinst, stepInst, hp, hd, hx, hw.scalar, int_scalar, word_int, hr, evmH, Fe.Sonatina.EvmOp.arity,
      Fe.Sonatina.EvmOp.memFree]

theorem returnDataCopy_rel {d p x : Fe.Sonatina.Operand} {addr q n k : Nat} {h : Fe.Sonatina.H.Val}
    (hinst : i.inst = .base (.evm .returnDataCopy [d, p, x])) (hargs : WordArgs P ps args [addr, q, n])
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hd : evalOp env d = some h) (hw : WordRel G addr h)
    (hp : evalOp env p = some (.int 256 q)) (hx : evalOp env x = some (.int 256 n))
    (hF : stepU S.module.structs F i = some (F', k)) (hrun : InstRun S I env hs i o) :
    InstRel (BuiltinRuns P regionLen creations .ReturnDataCopy ps res tyArgs args I s w) β F' G s .erased i.dsts
      env o := by
  have hrd : w.returnData = hs.world.returnData := hrel.world.2.2.1
  by_cases hin : q + n ≤ w.returnData.size
  · have heq : w.returnData.readWithPadding q n = w.returnData.extract q (q + n) := by
      by_cases h0 : n = 0
      · subst h0
        exact eq_of_size_zero (Fe.Sonatina.H.readWithPadding_size w.returnData q 0)
          (by rw [ByteArray.size_extract]; omega)
      · exact Reasoning.Theory.readWithPadding_eq_extract_unbounded _ _ _ (Nat.pos_of_ne_zero h0) hin
    have hsz : (w.returnData.extract q (q + n)).size = n := by rw [← heq, Fe.Sonatina.H.readWithPadding_size]
    have hF' : F.write (F.op d) (w.returnData.extract q (q + n)).size = some F' := by
      refine writeV_size (k := k) hf hx hsz ?_
      simpa only [stepU, hinst, touchesHeap, ite_true, List.map_cons, List.map_nil, evmU] using hF
    refine write_rel rfl hf hrel hd hw hF' (exec_returnDataCopy hargs hin) (fun r hr => ?_) hrun
    rw [hsz] at hr
    rw [← heq, hrd]
    simp [hinst, stepInst, hp, hd, hx, hw.scalar, int_scalar, word_int, hr, evmH, Fe.Sonatina.EvmOp.arity,
      Fe.Sonatina.EvmOp.memFree, ← hrd, Nat.not_lt.mpr hin]
  · have hi : stepInst S.ctx I env hs i.inst = .exit .oob := by
      simp [hinst, stepInst, hp, hd, hx, hw.scalar, int_scalar, word_int, evmH, Fe.Sonatina.EvmOp.arity,
        Fe.Sonatina.EvmOp.memFree, ← hrd, Nat.lt_of_not_le hin]
    rw [hrun.of_exit hi]
    exact ⟨_, exec_returnDataCopy_oob hargs (Nat.lt_of_not_le hin), _, rfl, .oob⟩

theorem mcopy_rel {d p x : Fe.Sonatina.Operand} {addr q n k : Nat} {h h' : Fe.Sonatina.H.Val}
    (hinst : i.inst = .base (.evm .mcopy [d, p, x])) (hargs : WordArgs P ps args [addr, q, n])
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hd : evalOp env d = some h) (hw : WordRel G addr h)
    (hp : evalOp env p = some h') (hw' : WordRel G q h') (hx : evalOp env x = some (.int 256 n))
    (hF : stepU S.module.structs F i = some (F', k)) (hrun : InstRun S I env hs i o) :
    InstRel (BuiltinRuns P regionLen creations .Mcopy ps res tyArgs args I s w) β F' G s .erased i.dsts env o := by
  have hsz := Fe.Sonatina.H.readWithPadding_size w.memory q n
  simp only [stepU, hinst, touchesHeap, ite_true, List.map_cons, List.map_nil, evmU] at hF
  split at hF
  · next hrd =>
    have hrd' : F.reads (F.op p) n = true := by
      unfold AbsU.readsV at hrd
      split at hrd
      · next m hm => rwa [hf.word hx hm] at hrd
      · cases hrd
    obtain ⟨hacc, hwr⟩ := hf.reads hrel hp hw' hrd'
    obtain ⟨r', hr', -⟩ := hrel.readRange hacc hwr
    have hcells := hrel.readCells hacc hwr hr'
    refine write_rel rfl hf hrel hd hw (writeV_size hf hx hsz hF) (exec_mcopy hargs) (fun r hr => ?_) hrun
    rw [hsz] at hr
    have hinit : ((hs.cells r' n).map MByte.init) = (w.memory.readWithPadding q n).toList.map MByte.byte := by
      rw [hcells, List.map_map]
      rfl
    simp [hinst, stepInst, hp, hd, hx, hw.scalar, hw'.scalar, int_scalar, word_int, hr, hr', evmH,
      Fe.Sonatina.EvmOp.arity, Fe.Sonatina.EvmOp.memFree, Fe.Sonatina.H.State.writeBytes, hinit]
  · cases hF

/-! ### Reads -/

theorem readsV_reads {p x : Fe.Sonatina.Operand} {n : Nat} (hf : HFacts β F G env hs)
    (hx : evalOp env x = some (.int 256 n)) (h : F.readsV (F.op p) (F.op x) = true) : F.reads (F.op p) n = true := by
  unfold AbsU.readsV at h
  split at h
  · next m hm => rwa [hf.word hx hm] at h
  · cases h

theorem keccak_rel {p x : Fe.Sonatina.Operand} {addr n k : Nat} {h : Fe.Sonatina.H.Val}
    (hinst : i.inst = .base (.evm .keccak256 [p, x])) (hargs : WordArgs P ps args [addr, n])
    (hres : isIntTy P res 256 false = true)
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hp : evalOp env p = some h) (hw : WordRel G addr h)
    (hx : evalOp env x = some (.int 256 n)) (hF : stepU S.module.structs F i = some (F', k))
    (hrun : InstRun S I env hs i o) :
    InstRel (BuiltinRuns P regionLen creations .Keccak256 ps res tyArgs args I s w) β F' G s (.word 256 false) i.dsts
      env o := by
  simp only [stepU, hinst, touchesHeap, ite_true, List.map_cons, List.map_nil, evmU, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hF
  obtain ⟨_, ⟨hrd, rfl⟩, rfl, -⟩ := hF
  obtain ⟨hacc, hwr⟩ := hf.reads hrel hp hw (readsV_reads hf hx hrd)
  obtain ⟨r, hr, hb⟩ := hrel.readRange hacc hwr
  obtain ⟨env', rfl, hbv⟩ := hrun.of_ok (vals := [.int 256
      (fromByteArrayBigEndian (KEC (w.memory.readWithPadding addr n)) % 2 ^ 256)]) (hs' := hs) (by
    simp [hinst, stepInst, hp, hx, hw.scalar, int_scalar, word_int, hr, hb, evmH, Fe.Sonatina.EvmOp.arity,
      Fe.Sonatina.EvmOp.memFree])
  obtain ⟨z, ty, hd, rfl⟩ := bindVals_single hbv
  exact ⟨_, _, G, exec_keccak256 hargs hres, W.le_refl G, rfl, rfl, hrel, hf.bind (avs := []) (by simp) hbv,
    .inr ⟨z, ty, _, hd, rfl, word_val (Nat.mod_lt _ (by decide))⟩⟩

theorem mload_rel {p : Fe.Sonatina.Operand} {addr k : Nat} {h : Fe.Sonatina.H.Val}
    (hinst : i.inst = .base (.mload p (.int 256))) (hargs : WordArgs P ps args [addr])
    (hres : isIntTy P res 256 false = true)
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hp : evalOp env p = some h) (hw : WordRel G addr h)
    (hF : stepU S.module.structs F i = some (F', k)) (hrun : InstRun S I env hs i o) :
    InstRel (BuiltinRuns P regionLen creations .Mload ps res tyArgs args I s w) β F' G s (.word 256 false) i.dsts
      env o := by
  have hty : Fe.Sonatina.H.Ty.value (.int 256) = true := by decide
  simp only [stepU, hinst, hty, Bool.true_and, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hF
  obtain ⟨hrd, rfl, -⟩ := hF
  obtain ⟨hacc, hwr⟩ := hf.reads hrel hp hw hrd
  obtain ⟨r, hr, hb⟩ := hrel.readRange hacc hwr
  have hcells := hrel.readCells hacc hwr hr
  set bs := w.memory.readWithPadding addr 32 with hbs
  have hlt : bytesNat bs % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
  rcases hacc with h0 | ⟨e, he, off, rfl, rfl, hfit⟩
  · cases h0
  obtain rfl : r = .at e.block off := by
    simp only [Fe.Sonatina.H.State.range] at hr
    split at hr
    · next h0 => cases h0
    · split at hr
      · simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hr
        exact hr.2.symm
      · cases hr
  simp only [Fe.Sonatina.H.State.cells] at hcells
  simp only [Fe.Sonatina.H.State.readBytes, Fe.Sonatina.H.State.cells, Option.map_eq_some_iff] at hb
  obtain ⟨l, hl, hbl⟩ := hb
  have hfr : Fe.Sonatina.H.fragsOf (bs.toList.map MByte.byte) = none := by
    have h32 : bs.toList.length = 32 := by
      rw [Fe.Sonatina.H.toList_length, hbs, Fe.Sonatina.H.readWithPadding_size]
    cases hc : bs.toList with
    | nil => rw [hc] at h32; cases h32
    | cons c cs => simp [Fe.Sonatina.H.fragsOf]
  have hld : hs.load e.block off (.int 256) = some (.int 256 (bytesNat bs % 2 ^ 256)) := by
    unfold Fe.Sonatina.H.State.load
    dsimp only
    rw [hl]
    dsimp only
    rw [hbl, uInt256OfByteArray_toNat, hcells, hfr]
    simp only [hlt, ite_true]
  obtain ⟨env', rfl, hbv⟩ := hrun.of_ok (vals := [.int 256 (bytesNat bs % 2 ^ 256)]) (hs' := hs) (by
    simp only [hinst, stepInst, hp, hw.scalar, hty, hr, hld, ite_true])
  obtain ⟨z, ty, hd, rfl⟩ := bindVals_single hbv
  exact ⟨_, _, G, exec_mload hargs hres, W.le_refl G, rfl, rfl, hrel, hf.bind (avs := []) (by simp) hbv,
    .inr ⟨z, ty, _, hd, rfl, word_val hlt⟩⟩

theorem ptrOffset_rel {p x : Fe.Sonatina.Operand} {addr n k : Nat} {h : Fe.Sonatina.H.Val}
    (hinst : i.inst = .base (.bin .add p x)) (hargs : WordArgs P ps args [addr, n]) (hres : isPtrTy P res = true)
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hp : evalOp env p = some h) (hw : WordRel G addr h)
    (hx : evalOp env x = some (.int 256 n)) (hside : heapSide F i.inst = true)
    (hF : stepU S.module.structs F i = some (F', k)) (hrun : InstRun S I env hs i o) :
    InstRel (BuiltinRuns P regionLen creations .PtrOffsetBytes ps res tyArgs args I s w) β F' G s .memWord i.dsts
      env o := by
  simp only [stepU, hinst, Option.map_eq_some_iff, Prod.mk.injEq] at hF
  obtain ⟨_, hF, rfl, -⟩ := hF
  simp only [heapSide, hinst] at hside
  split at hside
  · next m hm =>
    rw [hf.word hx hm] at hside
    obtain ⟨⟨a, len, wr, off⟩, hrng⟩ := Option.isSome_iff_exists.mp hside
    obtain ⟨b, rfl, hβ, hB, -, -⟩ := hf.range hrel hp hw hrng
    obtain ⟨⟨e, he, rfl, rfl⟩, -⟩ := hf.op hB hβ
    obtain ⟨e', he', hb, -, rfl⟩ := hw
    obtain rfl := hrel.heap.eq_of_block he' he hb
    have hle : off + n ≤ e'.len := by
      simp only [AbsU.range] at hrng
      split at hrng
      · split at hrng
        · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hrng
          obtain ⟨h1, -, rfl, -, rfl⟩ := hrng
          exact h1
        · cases hrng
      · cases hrng
    have hmem := (hrel.heap.inMem e' he).2
    have hlt := hrel.heap.memLt
    unfold UInt256.size at hlt
    obtain ⟨env', rfl, hbv⟩ := hrun.of_ok (vals := [.ptr e'.block (off + n)]) (hs' := hs) (by
      simp only [hinst, stepInst, hp, hx, Fe.Sonatina.H.Val.isScalar, ite_true,
        ptrOffset_binVal hs e'.block off n (by omega)])
    obtain ⟨z, ty, hd, rfl⟩ := bindVals_single hbv
    refine ⟨_, _, G, exec_ptrOffset hargs hres, W.le_refl G, rfl, rfl, hrel, factsStep_sound hf hrun (W.le_refl G) hF,
      .inr ⟨z, ty, _, hd, rfl, e', he, rfl, hle, ?_⟩⟩
    rw [Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  · cases hside

theorem log_rel {p x : Fe.Sonatina.Operand} {ts : List Fe.Sonatina.Operand} {addr n k : Nat} {tw : List Nat}
    {h : Fe.Sonatina.H.Val} {bn : Fe.IR.Builtin} (hbn : logOf ts.length = some bn)
    (hinst : i.inst = .base (.evm (.log ts.length) (p :: x :: ts))) (hargs : WordArgs P ps args (addr :: n :: tw))
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hp : evalOp env p = some h) (hw : WordRel G addr h)
    (hx : evalOp env x = some (.int 256 n)) (ht : OpsRel G env tw (ts.map (·, false)))
    (hF : stepU S.module.structs F i = some (F', k)) (hrun : InstRun S I env hs i o) :
    InstRel (BuiltinRuns P regionLen creations bn ps res tyArgs args I s w) β F' G s .erased i.dsts env o := by
  have htv : ∀ {ts : List Fe.Sonatina.Operand} {tw : List Nat}, OpsRel G env tw (ts.map (·, false)) →
      ts.mapM (evalOp env) = some (tw.map (.int 256)) ∧ ts.length = tw.length := by
    intro ts
    induction ts with
    | nil => intro tw h; cases tw <;> simp [OpsRel] at h ⊢
    | cons t ts ih =>
      intro tw h
      cases tw with
      | nil => simp [OpsRel] at h
      | cons m tw =>
        simp only [List.map_cons, OpsRel, true_implies] at h
        obtain ⟨⟨v, hv, -, rfl⟩, h⟩ := h
        obtain ⟨h1, h2⟩ := ih h
        simp [List.mapM_cons, hv, h1, h2]
  obtain ⟨htm, htl⟩ := htv ht
  have h4 : ts.length ≤ 4 := by unfold logOf at hbn; split at hbn <;> first | omega | cases hbn
  simp only [stepU, hinst, touchesHeap, ite_true, List.map_cons, evmU, Option.map_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hF
  obtain ⟨_, ⟨hrd, rfl⟩, rfl, -⟩ := hF
  obtain ⟨hacc, hwr⟩ := hf.reads hrel hp hw (readsV_reads hf hx hrd)
  obtain ⟨r, hr, hb⟩ := hrel.readRange hacc hwr
  have hexec := exec_log (P := P) (res := res) (tyArgs := tyArgs) (regionLen := regionLen) (creations := creations)
    (I := I) (s := s) (w := w) hargs (by rw [← htl]; exact hbn)
  have hinstr : stepInst S.ctx I env hs i.inst =
      evmH I hs (.log ts.length) (h :: .int 256 n :: tw.map (.int 256)) := by
    simp [hinst, stepInst, hp, hx, htm, hw.scalar, int_scalar]
  have hlog : evmH I hs (.log ts.length) (h :: .int 256 n :: tw.map (.int 256)) =
      if I.perm then .ok [] { hs with world := pushLog hs.world (mkLog I tw (w.memory.readWithPadding addr n)) }
      else .exit .static := by
    unfold evmH
    have hari : (Fe.Sonatina.EvmOp.log tw.length).arity = some (tw.length + 1 + 1, 0) := by
      simp [Fe.Sonatina.EvmOp.arity, ← htl, h4]
    have htw : (tw.map (Fe.Sonatina.H.Val.int 256)).map hs.uword = tw.map UInt256.ofNat := by
      rw [List.map_map]; rfl
    simp only [htl, hari, List.length_cons, List.length_map, Option.map_some, bne_self_eq_false, Bool.false_eq_true,
      ite_false, Fe.Sonatina.EvmOp.memFree, word_int, hr, hb, htw, Fe.Sonatina.H.liftFe, Fe.EVM.exec_emit]
    cases I.perm <;> rfl
  rw [hlog] at hinstr
  cases hperm : I.perm with
  | false =>
    rw [hperm] at hinstr hexec
    rw [hrun.of_exit hinstr]
    exact ⟨_, hexec, _, rfl, .static⟩
  | true =>
    rw [hperm] at hinstr hexec
    obtain ⟨env', rfl, hbv⟩ := hrun.of_ok hinstr
    obtain ⟨hd, rfl⟩ := bindVals_none hbv
    obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := hrel.world
    have hworld : WorldRel (pushLog w (mkLog I tw (w.memory.readWithPadding addr n)))
        { hs with world := pushLog hs.world (mkLog I tw (w.memory.readWithPadding addr n)) } :=
      ⟨hw1, by simp [pushLog, hw2], hw3, hw4, hw5⟩
    exact ⟨_, _, G, hexec, W.le_refl G, rfl, rfl, hrel.setWorld hworld rfl rfl rfl,
      (hf.bind (avs := []) (by simp) hbv).mono (W.le_refl G) (Nat.le_refl _) fun _ _ => rfl,
      .inl ⟨hd, rfl, rfl⟩⟩

end Rules

end Fe.Link2
