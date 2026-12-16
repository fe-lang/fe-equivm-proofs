import Fe.Sonatina.Link2.MappingSlotHelpers
import Fe.Sonatina.Link2.HeapWrite

/-!
# The spec's raw memory builtins on words

What `intrinsic` does for `malloc`, the stores, the copies, the hashes and the logs, given the words its arguments are:
one equation per builtin, whatever its parameters' types are called.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem

/-- `x` as a host word (`toWord`), if it is an integer or a pointer. -/
def wordVal? : Value → Option Nat
  | .int n => some (n % (wordMod : Int)).toNat
  | .ptr a => some a
  | _ => none

/-- The type of a parameter `toWord` reads: it and, for a capability, its target are the program's. -/
def wordParam (P : Program) (p : TypeId) : Bool := (P.types[p]?).isSome && (P.types[unwrapViewTy P p]?).isSome

theorem toWord_param {P : Program} {p : TypeId} {x : Value} {n : Nat} (hp : wordParam P p = true)
    (hx : wordVal? x = some n) : (toWord P (unwrapViewTy P p) x : InterpM Env World Nat) = pure n := by
  simp only [wordParam, Bool.and_eq_true] at hp
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hp.2
  unfold toWord
  rw [peelScalar]
  cases x <;> simp only [wordVal?, reduceCtorEq, Option.some.injEq] at hx <;> subst hx <;>
    simp [typeInfo, hi, expectSome_some, Value.single?]

/-- The arguments are the words `ws`, the parameters' types read as words. -/
structure WordArgs (P : Program) (ps : Array TypeId) (args : Array Value) (ws : List Nat) : Prop where
  size : ps.size = args.size
  par : ∀ p ∈ ps.toList, wordParam P p = true
  val : args.toList.mapM wordVal? = some ws

theorem WordArgs.scalar {P : Program} {ps : Array TypeId} {args : Array Value} {ws : List Nat}
    (h : WordArgs P ps args ws) {host : Fe.Host.Host Env World} :
    (scalarArgs P host false ps args : InterpM Env World (Array TypeId × Array Value)) =
      pure (ps.map (unwrapViewTy P), args) := by
  obtain ⟨hs, hp, hv⟩ := h
  rcases ps with ⟨ps⟩
  rcases args with ⟨args⟩
  simp only [List.size_toArray] at hs
  have key : ∀ (ps : List TypeId) (args : List Value) (ws : List Nat), ps.length = args.length →
      (∀ p ∈ ps, wordParam P p = true) → args.mapM wordVal? = some ws →
      (ps.zip args).mapM (fun (x : TypeId × Value) => (do
        match (← typeInfo P x.1).kind, x.2 with
        | .capability _ target, .ref r => pure (target, ← loadRef P host r target)
        | .capability _ target, arg => pure (target, arg)
        | _, arg => pure (x.1, arg) : InterpM Env World (TypeId × Value))) =
        pure ((ps.map (unwrapViewTy P)).zip args) := by
    intro ps
    induction ps with
    | nil => intro args ws hl _ _; cases args <;> simp at hl ⊢
    | cons p ps ih =>
      intro args ws hl hp hv
      cases args with
      | nil => simp at hl
      | cons a args =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨n, hn, ns, hns, -⟩ := hv
        have h1 := hp p List.mem_cons_self
        simp only [wordParam, Bool.and_eq_true] at h1
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h1.1
        simp only [List.zip_cons_cons, List.mapM_cons, List.map_cons,
          ih args ns (by simpa using hl) (fun q hq => hp q (List.mem_cons_of_mem _ hq)) hns]
        cases a <;> simp only [wordVal?, reduceCtorEq] at hn <;>
          cases hk : i.kind <;> simp [typeInfo, hi, expectSome_some, hk, unwrapViewTy]
  simp only [scalarArgs, Array.mapM_eq_mapM_toList, Array.toList_zip, Bool.false_eq_true, ite_false]
  erw [key ps args ws hs (by simpa using hp) (by simpa using hv)]
  have hl : (ps.map (unwrapViewTy P)).length = args.length := by simpa using hs
  simp [List.map_fst_zip (Nat.le_of_eq hl), List.map_snd_zip (Nat.le_of_eq hl.symm)]

theorem mapM_getElem? {α β : Type} {f : α → Option β} : ∀ {l : List α} {m : List β} {i : Nat} {b : β},
    l.mapM f = some m → m[i]? = some b → ∃ a, l[i]? = some a ∧ f a = some b
  | [], m, i, b, h, hb => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp at hb
  | a :: l, m, i, b, h, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨n, hn, ns, hns, rfl⟩ := h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hb ⊢; subst hb; exact ⟨a, rfl, hn⟩
    | succ i => simp only [List.getElem?_cons_succ] at hb ⊢; exact mapM_getElem? hns hb

/-- The word of argument `i`, as `intrinsic` reads it. -/
theorem WordArgs.word {P : Program} {ps : Array TypeId} {args : Array Value} {ws : List Nat}
    (h : WordArgs P ps args ws) {i n : Nat} (hi : ws[i]? = some n) {s t : String} :
    ((expectSome s (ps.map (unwrapViewTy P))[i]? >>= fun p => expectSome t args[i]? >>= fun x => toWord P p x) :
      InterpM Env World Nat) = pure n := by
  obtain ⟨x, hx, hn⟩ := mapM_getElem? h.val hi
  have hlt : i < args.size := by
    have := (List.getElem?_eq_some_iff.mp hx).1; simpa using this
  have hlt' : i < ps.size := h.size ▸ hlt
  have hx' : args[i]? = some x := by rw [← Array.getElem?_toList]; exact hx
  have hp : ps[i]? = some ps[i] := Array.getElem?_eq_getElem hlt'
  simp only [Array.getElem?_map, hp, Option.map_some, hx', expectSome_some, pure_bind]
  exact toWord_param (h.par _ (by simp)) hn

theorem WordArgs.length {P : Program} {ps : Array TypeId} {args : Array Value} {ws : List Nat}
    (h : WordArgs P ps args ws) : args.size = ws.length := by
  have : ∀ {l : List Value} {m : List Nat}, l.mapM wordVal? = some m → l.length = m.length := by
    intro l
    induction l with
    | nil => intro m h; simp at h; subst h; rfl
    | cons a l ih =>
      intro m h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨n, -, ns, hns, rfl⟩ := h
      simp [ih hns]
  simpa using this h.val

/-- The builtin `bn` on `args` from `s` and `w` gives the value `x` and the world `w'`, or exits. -/
def BuiltinRuns (P : Program) (regionLen : Nat) (creations : List (String × ByteArray)) (bn : Fe.IR.Builtin)
    (ps : Array TypeId) (res : TypeId) (tyArgs : Array TypeId) (args : Array Value) (I : ExecutionEnv)
    (s : InterpState) (w : World) : Except (Exit World) (Value × World) → Prop
  | .ok (x, w') => ((intrinsic P (specHost regionLen creations) (.builtin bn) ps res tyArgs args).run s).run.exec I w =
      some (.ok (.ok (x, s), w'))
  | .error e => ((intrinsic P (specHost regionLen creations) (.builtin bn) ps res tyArgs args).run s).run.exec I w =
      some (.error e)

section Exec

variable {P : Program} {ps : Array TypeId} {args : Array Value} {res : TypeId} {tyArgs : Array TypeId}
  {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {s : InterpState} {w : World}

private theorem orElse_res (res : TypeId) (o : Option TypeId) : ∃ t, (o <|> some res) = some t := by cases o <;> simp

private theorem exec_lift {α : Type} {m : FeM α} {k : α → InterpM Env World Value} {a : α} {w' : World}
    (h : m.exec I w = some (.ok (a, w'))) :
    ((liftHost m >>= k).run s).run.exec I w = ((k a).run s).run.exec I w' := by
  simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
  have h' : ((liftHost m : InterpM Env World α).run s).run.exec I w = some (.ok (.ok (a, s), w')) := by
    change ((fun a => Except.ok (a, s)) <$> m : FeM (Except SpecError (α × InterpState))).exec I w = _
    simp [Fe.M.exec_map, h]
  rw [h']

private theorem exec_lift_error {α : Type} {m : FeM α} {k : α → InterpM Env World Value} {e : Exit World}
    (h : m.exec I w = some (.error e)) : ((liftHost m >>= k).run s).run.exec I w = some (.error e) := by
  simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
  have h' : ((liftHost m : InterpM Env World α).run s).run.exec I w = some (.error e) := by
    change ((fun a => Except.ok (a, s)) <$> m : FeM (Except SpecError (α × InterpState))).exec I w = _
    simp [Fe.M.exec_map, h]
  rw [h']

local macro "builtin_eq " h:ident " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  unfold BuiltinRuns
  obtain ⟨t, ht⟩ := orElse_res res (ps.map (unwrapViewTy P))[0]?
  unfold intrinsic
  simp only [($h).size, bne_self_eq_false, Bool.false_eq_true, ite_false, ($h).scalar, pure_bind, ht, expectSome_some,
    $ls,*]))

/-! ### Writes -/

theorem exec_mstore {p x : Nat} (h : WordArgs P ps args [p, x]) :
    BuiltinRuns P regionLen creations .Mstore ps res tyArgs args I s w
      (.ok (unitValue, memPut w p (natBytes x 32))) := by
  builtin_eq h [h.word (i := 0) (n := p) rfl, h.word (i := 1) (n := x) rfl]
  rfl

theorem exec_mstore8 {p x : Nat} (h : WordArgs P ps args [p, x]) :
    BuiltinRuns P regionLen creations .Mstore8 ps res tyArgs args I s w
      (.ok (unitValue, memPut w p (natBytes x 1))) := by
  builtin_eq h [h.word (i := 0) (n := p) rfl, h.word (i := 1) (n := x) rfl]
  rfl

theorem exec_zeroMem {p n : Nat} (h : WordArgs P ps args [p, n]) :
    BuiltinRuns P regionLen creations .ZeroMem ps res tyArgs args I s w
      (.ok (unitValue, memPut w p (⟨Array.replicate n 0⟩ : ByteArray))) := by
  builtin_eq h [h.word (i := 0) (n := p) rfl, h.word (i := 1) (n := n) rfl]
  rfl

theorem exec_mcopy {d p n : Nat} (h : WordArgs P ps args [d, p, n]) :
    BuiltinRuns P regionLen creations .Mcopy ps res tyArgs args I s w
      (.ok (unitValue, memPut w d (w.memory.readWithPadding p n))) := by
  builtin_eq h [h.word (i := 0) (n := d) rfl, h.word (i := 1) (n := p) rfl, h.word (i := 2) (n := n) rfl]
  rfl

theorem exec_callDataCopy {d p n : Nat} (h : WordArgs P ps args [d, p, n]) :
    BuiltinRuns P regionLen creations .CallDataCopy ps res tyArgs args I s w
      (.ok (unitValue, memPut w d (I.calldata.readWithPadding p n))) := by
  builtin_eq h [h.word (i := 0) (n := d) rfl, h.word (i := 1) (n := p) rfl, h.word (i := 2) (n := n) rfl]
  rfl

theorem exec_codeCopy {d p n : Nat} (h : WordArgs P ps args [d, p, n]) :
    BuiltinRuns P regionLen creations .CodeCopy ps res tyArgs args I s w
      (.ok (unitValue, memPut w d (I.code.readWithPadding p n))) := by
  builtin_eq h [h.word (i := 0) (n := d) rfl, h.word (i := 1) (n := p) rfl, h.word (i := 2) (n := n) rfl]
  rfl

theorem exec_returnDataCopy {d p n : Nat} (h : WordArgs P ps args [d, p, n]) (hn : p + n ≤ w.returnData.size) :
    BuiltinRuns P regionLen creations .ReturnDataCopy ps res tyArgs args I s w
      (.ok (unitValue, memPut w d (w.returnData.extract p (p + n)))) := by
  builtin_eq h [h.word (i := 0) (n := d) rfl, h.word (i := 1) (n := p) rfl, h.word (i := 2) (n := n) rfl]
  rw [exec_lift (a := w.returnData.extract p (p + n)) (w' := w)]
  · rfl
  · change (do let d := (← get).returnData; if p + n > d.size then Fe.M.fail .oob else pure (d.extract p (p + n)) :
      FeM ByteArray).exec I w = _
    simp [Nat.not_lt.mpr hn]

theorem exec_returnDataCopy_oob {d p n : Nat} (h : WordArgs P ps args [d, p, n]) (hn : w.returnData.size < p + n) :
    BuiltinRuns P regionLen creations .ReturnDataCopy ps res tyArgs args I s w (.error .oob) := by
  builtin_eq h [h.word (i := 0) (n := d) rfl, h.word (i := 1) (n := p) rfl, h.word (i := 2) (n := n) rfl]
  rw [exec_lift_error]
  change (do let d := (← get).returnData; if p + n > d.size then Fe.M.fail .oob else pure (d.extract p (p + n)) :
    FeM ByteArray).exec I w = _
  simp [hn]

/-! ### Reads and the rest -/

private theorem ofWord_mod {ty : TypeId} (h : isIntTy P ty 256 false = true) (k : Nat) :
    (ofWord P (P.types.size + 1) ty k : InterpM Env World Value) = pure (.int (k % 2 ^ 256 : Nat)) := by
  unfold isIntTy at h
  cases hi : P.types[ty]? with
  | none => simp [hi] at h
  | some info =>
    rw [hi] at h; simp only [beq_iff_eq] at h
    rw [ofWord]
    simp [typeInfo, hi, expectSome_some, h, Sem.IntTy.ofPattern]

theorem exec_malloc {n : Nat} (h : WordArgs P ps args [n]) (hres : isPtrTy P res = true)
    (hlt : w.memory.size + n < UInt256.size) :
    BuiltinRuns P regionLen creations .Malloc ps res tyArgs args I s w (.ok (.ptr w.memory.size,
      { w with memory := w.memory ++ ⟨Array.replicate n 0⟩ })) := by
  builtin_eq h [h.word (i := 0) (n := n) rfl, ofWord_ptr hres]
  have h1 : (UInt256.ofNat n).toNat = n := UInt256.toNat_ofNat_of_lt (by omega)
  have h2 : (UInt256.ofNat w.memory.size).toNat = w.memory.size := UInt256.toNat_ofNat_of_lt (by omega)
  have h3 : w.memory.size % wordMod = w.memory.size := Nat.mod_eq_of_lt (by
    unfold UInt256.size at hlt; unfold wordMod; omega)
  rw [exec_lift (a := w.memory.size) (w' := { w with memory := w.memory ++ ⟨Array.replicate n 0⟩ })]
  · simp [h3]
  · change (do return (← alloc (.ofNat n)).toNat : FeM Nat).exec I w = _
    simp [alloc, h1, h2, hlt]

theorem exec_keccak256 {p n : Nat} (h : WordArgs P ps args [p, n]) (hres : isIntTy P res 256 false = true) :
    BuiltinRuns P regionLen creations .Keccak256 ps res tyArgs args I s w (.ok (.int
      (fromByteArrayBigEndian (KEC (w.memory.readWithPadding p n)) % 2 ^ 256 : Nat), w)) := by
  builtin_eq h [h.word (i := 0) (n := p) rfl, h.word (i := 1) (n := n) rfl, ofWord_mod hres]
  rfl

theorem exec_ptrOffset {p n : Nat} (h : WordArgs P ps args [p, n]) (hres : isPtrTy P res = true) :
    BuiltinRuns P regionLen creations .PtrOffsetBytes ps res tyArgs args I s w (.ok (.ptr ((p + n) % 2 ^ 256), w)) := by
  builtin_eq h [h.word (i := 0) (n := p) rfl, h.word (i := 1) (n := n) rfl, ofWord_ptr hres, wordMod, Nat.mod_mod]
  rfl

theorem exec_mload {p : Nat} (h : WordArgs P ps args [p]) (hres : isIntTy P res 256 false = true) :
    BuiltinRuns P regionLen creations .Mload ps res tyArgs args I s w (.ok (.int
      (bytesNat (w.memory.readWithPadding p 32) % 2 ^ 256 : Nat), w)) := by
  builtin_eq h [h.word (i := 0) (n := p) rfl, ofWord_mod hres]
  rfl

theorem exec_revert {p n : Nat} (h : WordArgs P ps args [p, n]) :
    BuiltinRuns P regionLen creations .Revert ps res tyArgs args I s w
      (.error (.revert (w.memory.readWithPadding p n))) := by
  builtin_eq h [h.word (i := 0) (n := p) rfl, h.word (i := 1) (n := n) rfl]
  rfl

/-- The log of the topics `ts` and the data `bs` under the call `I`. -/
def mkLog (I : ExecutionEnv) (ts : List Nat) (bs : ByteArray) : LogEntry :=
  ⟨I.codeOwner, (ts.map UInt256.ofNat).toArray, bs⟩

/-- `w` with one log more. -/
def pushLog (w : World) (l : LogEntry) : World := { w with logs := w.logs.push l }

/-- The builtin of a log of `k` topics. -/
def logOf : Nat → Option Fe.IR.Builtin
  | 0 => some .Log0
  | 1 => some .Log1
  | 2 => some .Log2
  | 3 => some .Log3
  | 4 => some .Log4
  | _ => none

theorem exec_log {p n : Nat} {ts : List Nat} {bn : Fe.IR.Builtin} (h : WordArgs P ps args (p :: n :: ts))
    (hb : logOf ts.length = some bn) :
    BuiltinRuns P regionLen creations bn ps res tyArgs args I s w
      (if I.perm then .ok (unitValue, pushLog w (mkLog I ts (w.memory.readWithPadding p n)))
       else .error .static) := by
  have hsz : args.size = ts.length + 2 := h.length
  have hts : ((List.range (args.size - 2)).toArray.mapM (fun i => do
      let p ← expectSome "builtin parameter" (ps.map (unwrapViewTy P))[i + 2]?
      let x ← expectSome "builtin argument" args[i + 2]?
      toWord P p x) : InterpM Env World (Array Nat)) = pure ts.toArray := by
    rw [hsz, Nat.add_sub_cancel]
    have : ∀ (l : List Nat) (f : Nat → InterpM Env World Nat), (∀ i n, l[i]? = some n → f i = pure n) →
        (List.range l.length).mapM f = pure l := by
      intro l
      induction l with
      | nil => intro f _; rfl
      | cons a l ih =>
        intro f hf
        rw [List.length_cons, List.range_succ_eq_map, List.mapM_cons, hf 0 a rfl, List.mapM_map,
          ih (f ∘ Nat.succ) fun i n hi => hf (i + 1) n (by simpa using hi)]
        rfl
    rw [Array.mapM_eq_mapM_toList, this ts _ fun i n hi => h.word (by simpa using hi)]
    rfl
  have hlog : ((specHost regionLen creations).log ts.toArray (w.memory.readWithPadding p n)).exec I w =
      if I.perm then some (.ok ((), pushLog w (mkLog I ts (w.memory.readWithPadding p n))))
      else some (.error .static) := by
    change (emit (ts.toArray.map UInt256.ofNat) _).exec I w = _
    rw [exec_emit]
    split <;> simp_all [pushLog, mkLog]
  have hbn : bn = .Log0 ∨ bn = .Log1 ∨ bn = .Log2 ∨ bn = .Log3 ∨ bn = .Log4 := by
    unfold logOf at hb; split at hb <;> simp_all
  have hgo : (((intrinsic P (specHost regionLen creations) (.builtin bn) ps res tyArgs args).run s).run.exec I w) =
      (((do
        liftHost ((specHost regionLen creations).log ts.toArray
          (← liftHost ((specHost regionLen creations).memRead p n)))
        pure unitValue : InterpM Env World Value).run s).run.exec I w) := by
    obtain ⟨t, ht⟩ := orElse_res res (ps.map (unwrapViewTy P))[0]?
    rcases hbn with rfl | rfl | rfl | rfl | rfl <;>
    · unfold intrinsic
      simp only [h.size, bne_self_eq_false, Bool.false_eq_true, ite_false, h.scalar, pure_bind, ht, expectSome_some,
        hts, h.word (i := 0) (n := p) rfl, h.word (i := 1) (n := n) rfl]
  have hread : ((specHost regionLen creations).memRead p n).exec I w =
      some (.ok (w.memory.readWithPadding p n, w)) := rfl
  cases hp : I.perm with
  | true =>
    rw [hp] at hlog
    simp only [BuiltinRuns, hgo, ite_true]
    rw [exec_lift hread, exec_lift hlog]
    rfl
  | false =>
    rw [hp] at hlog
    simp only [BuiltinRuns, hgo, Bool.false_eq_true, ite_false]
    rw [exec_lift hread, exec_lift_error hlog]

end Exec

end Fe.Link2
