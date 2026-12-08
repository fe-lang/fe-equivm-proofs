import Fe.Sonatina.Stage3.Place.DeployAppend

/-!
# The deployed code is the runtime the runtime half is about

`slice1_sound` says the init bytes deploy as H's init section does, and the runtime bytes run as
H's runtime section does, but nothing in its three hypotheses ties what the init section
returns, `evm_return_code o l`, a slice of the running code (`I.code.readWithPadding o l`), to
`s.code "runtime"` (review 27, H2).  This file adds that link, without changing a definition or
statement of the chain:

- `Sidecar.embedsRuntime s`: the init section's symbol for the embedded runtime section (`embed
  .runtime as &sym` in the object), `(off, size)` in its symbol table, lies in the init bytes,
  and the init bytes there are `s.code "runtime"` (`embedsRuntime_read`: any code that starts
  with the init bytes reads the runtime bytes there).
- `HSection.deployTail hs sym`: a syntactic check of H's init section, block by block (`HBlock.tailOf`):
  no `evm_stop`, `evm_self_destruct` or `evm_return_word` (`evm_revert_word` reverts, and is
  allowed); every `evm_return_code` ends its block as `v = sym_addr sym; v' = sym_size sym;
  evm_return_code v v'` (the code at the symbol, `K = 0`); every `evm_return` ends its block as the
  append of `DeployAppend.lean` (`HBlock.appends`: the code at the symbol followed by `K` bytes),
  its variables of known values (`knownOk`); all agree on one `K`.  No statement ends the run with
  `stop` (`stepInst_noStop`): every EVM operation of H returns, fails or diverges, a message call
  or creation included, whose callee's halt is the callee's own (`evmH_noStop`).
  `deploy_stop_data`: every run of H's init section that stops returns the code at the symbol
  followed by `K` bytes (`StopsWithTail`).
- `slice1_deploy_runtime`: under `slice1_sound`'s hypotheses and `Sidecar.deployTail` (both
  checks, and the runtime bytes and `K` bytes under `2 ^ 256`), on every deployment the run of
  H's init section that the bytes agree with, if it stops, returns `s.code "runtime"` followed
  by `K` bytes; and `slice1_deploy_code`: a deployment by the init bytes that succeeds returns
  `s.code "runtime"` followed by `K` bytes, unless H's run is `ub` or `exhausted`.

A constructor with no immutable fields has `K = 0` (`tail_zero`); one with immutables appends
their `K` bytes, which the runtime reads as code: `RefinesOnH` speaks of any code that starts
with the runtime bytes.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Ethereum Ethereum.EVM

/-! ## The init bytes embed the runtime bytes -/

/-- The symbol under which the init section of the sidecar's object embeds its runtime section
    (`embed .runtime as &sym`). -/
def _root_.Fe.Sonatina.Sidecar.runtimeSym (s : Sidecar) : Option String :=
  ((s.objects.find? (·.name == s.object)).bind (·.sections.find? (·.name == "init"))).bind
    fun sec => (sec.embeds.find? (·.2 == "runtime")).map (·.1)

/-- The place and size of the runtime section's symbol in the init section's symbol table. -/
def _root_.Fe.Sonatina.Sidecar.runtimeAt (s : Sidecar) : Option (Nat × Nat) :=
  s.runtimeSym.bind fun sym => (((s.section? "init").map (·.symbols)).getD []).lookup sym

/-- The init bytes hold the runtime bytes at the runtime section's symbol.  The bytes are
    compared as lists, which the kernel evaluates (it does not get through `ByteArray.extract`
    in reasonable time). -/
def _root_.Fe.Sonatina.Sidecar.embedsRuntime (s : Sidecar) : Bool :=
  match s.runtimeAt with
  | some (off, size) => decide (off + size ≤ (s.code "init").size) &&
      ((s.code "init").data.toList.drop off).take size == (s.code "runtime").data.toList
  | none => false

theorem getD_eq_getElem {a : Array UInt8} {i : Nat} (h : i < a.size) : a.getD i 0 = a[i] := by
  simp [Array.getD_eq_getD_getElem?, h]

/-- A read inside a prefix of the code. -/
theorem readWithPadding_prefix (M T : ByteArray) {a n : Nat} (h : a + n ≤ M.size) :
    (M ++ T).readWithPadding a n = M.extract a (a + n) := by
  have hs : ((M ++ T).readWithPadding a n).data.size = n := Check.readWithPadding_size' _ _ _
  have he : (M.extract a (a + n)).data.size = n := by
    simp only [ByteArray.data_extract, Array.size_extract]
    have : M.size = M.data.size := rfl
    omega
  apply ByteArray.ext
  apply Array.ext (hs.trans he.symm)
  intro i h1 h2
  have hi : i < n := hs ▸ h1
  have hM : a + i < M.data.size := by change a + i < M.size; omega
  rw [← getD_eq_getElem h1, Check.readWithPadding_getD _ _ _ _ hi, ByteArray.data_append,
    Array.getD_eq_getD_getElem?, Array.getElem?_append_left hM, Array.getElem?_eq_getElem hM,
    Option.getD_some]
  simp [ByteArray.data_extract, Array.getElem_extract]

/-- With `embedsRuntime`, any code that starts with the init bytes reads the runtime bytes at the
    runtime section's symbol. -/
theorem embedsRuntime_read {s : Sidecar} (he : s.embedsRuntime = true) :
    ∃ off size, s.runtimeAt = some (off, size) ∧
      ∀ args : ByteArray, (s.code "init" ++ args).readWithPadding off size = s.code "runtime" := by
  unfold Sidecar.embedsRuntime at he
  split at he
  · next off size hat =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    refine ⟨off, size, hat, fun args => ?_⟩
    rw [readWithPadding_prefix _ _ he.1]
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      Nat.add_sub_cancel_left]
    exact he.2
  · cases he

/-! ## H's init section returns the code at the symbol -/

/-- A terminator other than `evm_return`, `evm_stop` and `evm_self_destruct`. -/
def _root_.Fe.Sonatina.Term.noStop : Term → Bool
  | .evmReturn .. | .evmStop | .evmSelfDestruct _ => false
  | _ => true

/-- The block ends `v = sym_addr sym; v' = sym_size sym; evm_return_code v v'`. -/
def _root_.Fe.Sonatina.H.HBlock.returnsSym (b : HBlock) (sym : String) : Bool :=
  match b.term, b.body.reverse with
  | .returnCode (.var a) (.var l),
      ⟨[(l', _)], .base (.symSize s₂)⟩ :: ⟨[(a', _)], .base (.symAddr s₁)⟩ :: _ =>
    a == a' && l == l' && a != l && s₁ == sym && s₂ == sym
  | _, _ => false

/-- How the block ends the run, as the deployment check reads it: `some none` for a block that never returns (a
    jump, a branch, a return to the caller, a revert), `some (some K)` for one that returns the code at `sym` followed
    by `K` bytes (`evm_return_code` of the symbol, `returnsSym`: `K = 0`; the append `appends`, its variables known in
    `f` as the symbol's place, size and size plus `K`: `K`), `none` for one the check refuses. -/
def _root_.Fe.Sonatina.H.HBlock.tailOf (b : HBlock) (syms : List (String × Nat × Nat)) (sym : String) (f : HFunc) :
    Option (Option Nat) :=
  match b.term with
  | .base (.evmReturn ..) => match b.appends, syms.lookup sym with
    | some (a, l, n, k), some (off, size) =>
      if size + k < 2 ^ 256 && knownOk syms f [(a, off), (l, size), (n, size + k)] then some (some k) else none
    | _, _ => none
  | .base t => if t.noStop then some none else none
  | .returnCode .. => if b.returnsSym sym then some (some 0) else none
  | .revertWord .. | .revertBareWord .. => some none
  | .returnWord .. => none

/-- The number of bytes every returning block of the section appends to the code at `sym`, when the check accepts each
    block (`HBlock.tailOf`) and they agree: `some 0` when none returns. -/
def _root_.Fe.Sonatina.H.HSection.deployTail (hs : HSection) (sym : String) : Option Nat :=
  let ts := hs.module.funcs.flatMap fun f => f.blocks.map (·.tailOf hs.symbols sym f)
  if ts.all (·.isSome) then
    match ts.filterMap id |>.filterMap id with
    | [] => some 0
    | k :: rest => if rest.all (· == k) then some k else none
  else none

theorem noStop_stuck {α : Type} : (stuck : FeM α).NoStop := by
  intro _ _ _ _ h; cases h

theorem noStop_selfAddress : Fe.EVM.selfAddress.NoStop := by
  unfold Fe.EVM.selfAddress; no_stop_core
theorem noStop_origin : Fe.EVM.origin.NoStop := by unfold Fe.EVM.origin; no_stop_core
theorem noStop_callvalue : Fe.EVM.callvalue.NoStop := by unfold Fe.EVM.callvalue; no_stop_core
theorem noStop_calldataload (o : UInt256) : (Fe.EVM.calldataload o).NoStop := by
  unfold Fe.EVM.calldataload; no_stop_core
theorem noStop_calldatasize : Fe.EVM.calldatasize.NoStop := by
  unfold Fe.EVM.calldatasize; no_stop_core
theorem noStop_codesize : Fe.EVM.codesize.NoStop := by unfold Fe.EVM.codesize; no_stop_core
theorem noStop_balance (a : UInt256) : (Fe.EVM.balance a).NoStop := by unfold Fe.EVM.balance; no_stop_core
theorem noStop_gasprice : Fe.EVM.gasprice.NoStop := by unfold Fe.EVM.gasprice; no_stop_core
theorem noStop_extcodesize (a : UInt256) : (Fe.EVM.extcodesize a).NoStop := by
  unfold Fe.EVM.extcodesize; no_stop_core
theorem noStop_extcodehash (a : UInt256) : (Fe.EVM.extcodehash a).NoStop := by
  unfold Fe.EVM.extcodehash; no_stop_core
theorem noStop_returndatasize : Fe.EVM.returndatasize.NoStop := by
  unfold Fe.EVM.returndatasize; no_stop_core
theorem noStop_blockhash (n : UInt256) : (Fe.EVM.blockhash n).NoStop := by
  unfold Fe.EVM.blockhash; no_stop_core
theorem noStop_coinbase : Fe.EVM.coinbase.NoStop := by unfold Fe.EVM.coinbase; no_stop_core
theorem noStop_timestamp : Fe.EVM.timestamp.NoStop := by unfold Fe.EVM.timestamp; no_stop_core
theorem noStop_blockNumber : Fe.EVM.blockNumber.NoStop := by
  unfold Fe.EVM.blockNumber; no_stop_core
theorem noStop_prevrandao : Fe.EVM.prevrandao.NoStop := by unfold Fe.EVM.prevrandao; no_stop_core
theorem noStop_gaslimit : Fe.EVM.gaslimit.NoStop := by unfold Fe.EVM.gaslimit; no_stop_core
theorem noStop_selfbalance : Fe.EVM.selfbalance.NoStop := by
  unfold Fe.EVM.selfbalance; no_stop_core
theorem noStop_basefee : Fe.EVM.basefee.NoStop := by unfold Fe.EVM.basefee; no_stop_core
theorem noStop_blobhash (i : UInt256) : (Fe.EVM.blobhash i).NoStop := by
  unfold Fe.EVM.blobhash; no_stop_core
theorem noStop_blobbasefee : Fe.EVM.blobbasefee.NoStop := by
  unfold Fe.EVM.blobbasefee; no_stop_core
theorem noStop_cload (o : UInt256) : (Fe.EVM.cload o).NoStop := by unfold Fe.EVM.cload; no_stop_core
theorem noStop_tload (k : UInt256) : (Fe.EVM.tload k).NoStop := by unfold Fe.EVM.tload; no_stop_core
theorem noStop_tstore (k v : UInt256) : (Fe.EVM.tstore k v).NoStop := by
  unfold Fe.EVM.tstore; no_stop_core

/-- Taking the next entry of the feed never stops the run: it gives the entry, or diverges. -/
theorem noStop_next : Fe.EVM.next.NoStop := by
  intro I w d w' h
  cases hf : w.feed <;> simp [Fe.EVM.next, hf] at h

theorem noStop_gas : Fe.EVM.gas.NoStop := by
  unfold Fe.EVM.gas; exact Fe.M.NoStop.bind noStop_next fun _ => Fe.M.NoStop.pure _

theorem noStop_diverge {α : Type} : (Fe.M.diverge : FeM α).NoStop := by
  intro _ _ _ _ h; simp at h

theorem noStop_set (w : World) : (set w : FeM PUnit).NoStop := by
  intro _ _ _ _ h; simp at h

/-- A memory-free EVM operation never stops the run. -/
theorem run_noStop {op : EvmOp} (args : List UInt256) (hm : op.memFree = true) :
    (op.run args).NoStop := by
  cases op <;> (try (simp [EvmOp.memFree] at hm; done)) <;>
    rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, args⟩⟩⟩⟩ <;> (unfold EvmOp.run; dsimp only) <;>
    first
      | exact noStop_stuck
      | exact Fe.M.NoStop.pure _
      | (refine Fe.M.NoStop.bind ?_ fun _ => Fe.M.NoStop.pure _
         first
          | with_reducible exact noStop_selfAddress | with_reducible exact noStop_balance _
          | with_reducible exact noStop_origin | with_reducible exact noStop_caller
          | with_reducible exact noStop_callvalue | with_reducible exact noStop_calldataload _
          | with_reducible exact noStop_calldatasize | with_reducible exact noStop_codesize
          | with_reducible exact noStop_gasprice | with_reducible exact noStop_extcodesize _
          | with_reducible exact noStop_extcodehash _ | with_reducible exact noStop_returndatasize
          | with_reducible exact noStop_blockhash _ | with_reducible exact noStop_coinbase
          | with_reducible exact noStop_timestamp | with_reducible exact noStop_blockNumber
          | with_reducible exact noStop_prevrandao | with_reducible exact noStop_gaslimit
          | with_reducible exact noStop_selfbalance | with_reducible exact noStop_basefee
          | with_reducible exact noStop_blobhash _ | with_reducible exact noStop_blobbasefee
          | with_reducible exact noStop_gas | with_reducible exact noStop_cload _
          | with_reducible exact noStop_sload _ | with_reducible exact noStop_sstore _ _
          | with_reducible exact noStop_tload _ | with_reducible exact noStop_tstore _ _)

/-- A message call's memory-free core never stops the run: the callee's halt is its own. -/
theorem noStop_messageCore (gasArg : UInt256) (source recipient t : AccountAddress)
    (value value' : UInt256) (input : ByteArray) (perm : Bool) :
    (messageCore gasArg source recipient t value value' input perm).NoStop := by
  intro I w data w' h
  cases hf : w.feed with
  | nil => simp [messageCore, Fe.EVM.next, hf] at h
  | cons s rest =>
    simp only [messageCore, Fe.EVM.next, hf, M.exec_bind, M.exec_read, M.exec_get, M.exec_set,
      M.exec_pure] at h
    split at h <;> simp at h

/-- A creation's memory-free core never stops the run: the new account's halt is its own. -/
theorem noStop_createCore (salt : Option ByteArray) (value : UInt256) (init : ByteArray) :
    (createCore salt value init).NoStop := by
  unfold createCore
  refine Fe.M.NoStop.bind Fe.M.NoStop.read fun I => ?_
  refine Fe.M.NoStop.ite _ Fe.M.NoStop.fail_static (Fe.M.NoStop.ite _ noStop_diverge ?_)
  refine Fe.M.NoStop.bind noStop_next fun s => Fe.M.NoStop.bind Fe.M.NoStop.get fun w => ?_
  dsimp only
  split <;> exact Fe.M.NoStop.bind (noStop_set _) fun _ => Fe.M.NoStop.pure _

/-- A run of the model library that `liftFe` lifts ends the run only as the computation ends. -/
theorem liftFe_exit {α : Type} {I : ExecutionEnv} {st : H.State} {m : FeM α}
    {k : α → H.State → IRes} {e : Exit World} (hk : ∀ a st', k a st' ≠ .exit e)
    (h : liftFe I st m k = .exit e) : m.exec I st.world = some (.error e) := by
  unfold liftFe at h
  split at h
  · cases h
  · next e' he => cases h; exact he
  · next a w _ => exact absurd h (hk _ _)

/-- A message call of H whose model call never stops never stops the run. -/
theorem callH_noStop {I : ExecutionEnv} {st : H.State} {ar : H.Range} {al : Nat} {rr : H.Range}
    {rl : UInt256} {fe : ByteArray → FeM (UInt256 × ByteArray)} (hfe : ∀ input, (fe input).NoStop)
    {d : ByteArray} {w : World} : callH I st ar al rr rl fe ≠ .exit (.stop d w) := by
  intro he
  unfold callH at he
  split at he
  · cases he
  · exact hfe _ I st.world d w (liftFe_exit (fun a _ h => by obtain ⟨_, _⟩ := a; cases h) he)

/-- No EVM operation of H ends the run with `stop`: a memory-free one runs the model library's
    operation (`run_noStop`), a message call or creation its memory-free core, whose callee's halt
    is its own (`noStop_messageCore`, `noStop_createCore`), the others return or fail. -/
theorem evmH_noStop {I : ExecutionEnv} {st : H.State} {op : EvmOp} {vs : List H.Val} {d : ByteArray}
    {w : World} : evmH I st op vs ≠ .exit (.stop d w) := by
  intro he
  unfold evmH at he
  split at he
  · cases he
  split at he
  · next hm =>
    refine run_noStop _ hm I st.world d w (liftFe_exit (fun _ _ => ?_) he)
    split <;> simp
  · cases op <;> (try dsimp only at he) <;> (repeat' split at he) <;> first
      | cases he
      | exact noStop_emit _ _ I _ d w (liftFe_exit (fun _ _ h => by cases h) he)
      | exact noStop_createCore _ _ _ I _ d w (liftFe_exit (fun _ _ h => by cases h) he)
      | exact callH_noStop
          (fun _ => Fe.M.NoStop.bind Fe.M.NoStop.read fun _ => noStop_messageCore _ _ _ _ _ _ _ _) he

/-- No instruction ends the run with `stop`. -/
theorem stepInst_noStop {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {i : HInst}
    {d : ByteArray} {w : World} : stepInst c I env st i ≠ .exit (.stop d w) := by
  intro he
  cases i with
  | base i =>
    cases i with
    | evm op args =>
      simp only [stepInst] at he
      split at he
      · split at he
        · exact evmH_noStop he
        · cases he
      · cases he
    | _ =>
      simp only [stepInst] at he
      repeat' split at he
      all_goals cases he
  | _ =>
    simp only [stepInst] at he
    repeat' split at he
    all_goals cases he

/-- A terminator of the list never stops the run. -/
theorem stepTerm_noStop {I : ExecutionEnv} {env : HEnv} {st : H.State} {t : Term}
    (h : t.noStop = true) {d : ByteArray} {w : World} :
    stepTerm I env st (.base t) ≠ .halt (.ends (.error (.stop d w))) := by
  intro he
  cases t <;> simp only [Term.noStop] at h <;> simp only [stepTerm] at he <;>
    (repeat' split at he) <;> simp_all

/-- No terminator ends the call by returning: a halt of H is an exit. -/
theorem stepTerm_not_ok {I : ExecutionEnv} {env : HEnv} {st : H.State} {t : Term}
    {r : ByteArray × World} : stepTerm I env st (.base t) ≠ .halt (.ends (.ok r)) := by
  intro he
  cases t <;> simp only [stepTerm] at he <;> (repeat' split at he) <;> simp_all

/-- `evm_revert_bare_word` reverts: it never returns or stops. -/
theorem stepTerm_revertBareWord {I : ExecutionEnv} {env : HEnv} {st : H.State} {a : Operand}
    {d : ByteArray} {w : World} :
    stepTerm I env st (.revertBareWord a) ≠ .halt (.ends (.ok (d, w))) ∧
      stepTerm I env st (.revertBareWord a) ≠ .halt (.ends (.error (.stop d w))) := by
  constructor <;> intro he <;> simp only [stepTerm] at he <;> (repeat' split at he) <;> simp_all

/-- `evm_revert_word` reverts: it never returns or stops. -/
theorem stepTerm_revertWord {I : ExecutionEnv} {env : HEnv} {st : H.State} {a b : Operand}
    {d : ByteArray} {w : World} :
    stepTerm I env st (.revertWord a b) ≠ .halt (.ends (.ok (d, w))) ∧
      stepTerm I env st (.revertWord a b) ≠ .halt (.ends (.error (.stop d w))) := by
  constructor <;> intro he <;> simp only [stepTerm] at he <;> (repeat' split at he) <;> simp_all

/-! ## What H's runs of such a section return -/

/-- A statement `x = sym_addr sym` or `x = sym_size sym` binds `x` to the symbol's place or
    size. -/
theorem execBody_sym {P : HSection} {I : ExecutionEnv} {env env' : HEnv} {st st' : H.State}
    {x : Nat} {t : Ty} {sym : String} {off size : Nat}
    (hsym : P.symbols.lookup sym = some (off, size)) :
    (ExecBody P I env [⟨[(x, t)], .base (.symAddr sym)⟩] st (.cont env' st') →
      env' = env.insert x (.int 256 off)) ∧
    (ExecBody P I env [⟨[(x, t)], .base (.symSize sym)⟩] st (.cont env' st') →
      env' = env.insert x (.int 256 size)) := by
  constructor <;> intro h <;> obtain ⟨vals, hb, hi | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, _, hi⟩ | ⟨_, hi⟩⟩ :=
    execBody_one h <;> (try cases hi) <;>
    simp only [stepInst, HSection.ctx, hsym, IRes.ok.injEq] at hi <;> obtain ⟨rfl, -⟩ := hi <;>
    exact (bindVals_one hb).2

/-- A block body that ends `a = sym_addr sym; l = sym_size sym` leaves `a` and `l` bound to the
    symbol's place and size. -/
theorem execBody_symTail {P : HSection} {I : ExecutionEnv} {env env₂ : HEnv} {st st₂ : H.State}
    {pre : List HStmt} {a l : Nat} {ta tl : Ty} {sym : String} {off size : Nat}
    (hsym : P.symbols.lookup sym = some (off, size)) (hne : a ≠ l)
    (h : ExecBody P I env (pre ++ [⟨[(a, ta)], .base (.symAddr sym)⟩,
      ⟨[(l, tl)], .base (.symSize sym)⟩]) st (.cont env₂ st₂)) :
    env₂[a]? = some (.int 256 off) ∧ env₂[l]? = some (.int 256 size) := by
  obtain ⟨_, _, -, h2⟩ := execBody_append h
  obtain ⟨_, _, h3, h4⟩ := execBody_append (xs := [_]) (ys := [_]) h2
  rw [(execBody_sym hsym).2 h4, (execBody_sym hsym).1 h3]
  refine ⟨?_, Std.TreeMap.getElem?_insert_self⟩
  rw [Std.TreeMap.getElem?_insert]
  simp only [compare_eq_iff_eq, Ne.symm hne, ↓reduceIte]
  exact Std.TreeMap.getElem?_insert_self

/-- Each block of a section `deployTail` accepts with `K` never returns, or returns the code at the symbol followed by
    `K` bytes. -/
theorem deployTail_block {hs : HSection} {sym : String} {K : Nat} (hd : hs.deployTail sym = some K) {f : HFunc}
    (hf : f ∈ hs.module.funcs) {b : HBlock} (hb : b ∈ f.blocks) :
    b.tailOf hs.symbols sym f = some none ∨ b.tailOf hs.symbols sym f = some (some K) := by
  unfold HSection.deployTail at hd
  dsimp only at hd
  split at hd
  · next hall =>
    have hmem : b.tailOf hs.symbols sym f ∈ hs.module.funcs.flatMap fun f => f.blocks.map (·.tailOf hs.symbols sym f) :=
      List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall _ hmem)
    rw [ht]
    cases t with
    | none => exact .inl rfl
    | some k =>
      right
      have hk : k ∈ ((hs.module.funcs.flatMap fun f => f.blocks.map (·.tailOf hs.symbols sym f)).filterMap id).filterMap
          id :=
        List.mem_filterMap.mpr ⟨some k, List.mem_filterMap.mpr ⟨_, ht ▸ hmem, rfl⟩, rfl⟩
      split at hd
      · next he => rw [he] at hk; cases hk
      · next k₀ rest he =>
        split at hd
        · next hr =>
          cases hd
          rw [he] at hk
          rcases List.mem_cons.mp hk with rfl | hk
          · rfl
          · exact congrArg _ (congrArg _ (beq_iff_eq.mp (List.all_eq_true.mp hr k hk)))
        · cases hd
  · cases hd

/-- A block `returnsSym` accepts. -/
theorem returnsSym_spec {b : HBlock} {sym : String} (h : b.returnsSym sym = true) :
    ∃ a l ta tl pre, b.term = .returnCode (.var a) (.var l) ∧ a ≠ l ∧
      b.body = pre ++ [⟨[(a, ta)], .base (.symAddr sym)⟩, ⟨[(l, tl)], .base (.symSize sym)⟩] := by
  unfold HBlock.returnsSym at h
  split at h
  · rename_i a l l' tl s₂ a' ta s₁ rest ht hb
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hne⟩, rfl⟩, rfl⟩ := h
    refine ⟨a, l, ta, tl, rest.reverse, ht, hne, ?_⟩
    rw [← List.reverse_reverse b.body, hb]
    simp
  · cases h

/-- A run that ends the call successfully, by returning or stopping, does so with `R` followed by `k` bytes. -/
def StopsWithTail (R : ByteArray) (k : Nat) (o : Outcome) : Prop :=
  ∀ d w, o = .ends (.ok (d, w)) ∨ o = .ends (.error (.stop d w)) → ∃ tail, d = R ++ tail ∧ tail.size = k

/-- A code that is `R` followed by no bytes is `R`. -/
theorem tail_zero {code R : ByteArray} (h : ∃ tail, code = R ++ tail ∧ tail.size = 0) : code = R := by
  obtain ⟨tail, rfl, ht⟩ := h
  obtain rfl : tail = ByteArray.empty := ByteArray.ext (Array.eq_empty_of_size_eq_zero ht)
  exact ByteArray.append_empty

/-- A run of statements that halts stops with `R` followed by `k` bytes, if it stops. -/
def _root_.Fe.Sonatina.H.BOut.stops (R : ByteArray) (k : Nat) : BOut → Prop
  | .halt o => StopsWithTail R k o
  | .cont .. => True

/-- A run of a function that halts stops with `R` followed by `k` bytes, if it stops. -/
def _root_.Fe.Sonatina.H.FOut.stops (R : ByteArray) (k : Nat) : FOut → Prop
  | .halt o => StopsWithTail R k o
  | .ret .. => True

/-- Every run of a function of a section that `deployTail` accepts with `K` that stops returns the code at the symbol
    followed by `K` bytes.  Along the run of each function, its variables of known values hold them (`EnvKnown`), which
    the append needs at its block (`appends_stop`). -/
theorem func_stops {P : HSection} {I : ExecutionEnv} {sym : String} {off size K : Nat}
    (hd : P.deployTail sym = some K) (hsym : P.symbols.lookup sym = some (off, size))
    {name : String} {args : List H.Val} {st : H.State} {o : FOut}
    (h : ExecFunc P I name args st o) : o.stops (I.code.readWithPadding off size) K :=
  ExecFunc.rec
    (motive_1 := fun _ _ _ o _ => o.stops (I.code.readWithPadding off size) K)
    (motive_2 := fun f env _ _ _ o _ => f ∈ P.module.funcs →
      (∀ ks, knownOk P.symbols f ks = true → EnvKnown ks env) → o.stops (I.code.readWithPadding off size) K)
    (motive_3 := fun _ _ _ o _ => o.stops (I.code.readWithPadding off size) K)
    (nil := trivial)
    (step := fun _ _ _ ih => ih)
    (exit := fun hi d w he => by
      rcases he with he | he <;> cases he
      exact absurd hi stepInst_noStop)
    (ub := fun _ d w he => by rcases he with he | he <;> cases he)
    (alloca := fun _ _ _ _ _ _ ih => ih)
    (objAlloc := fun _ _ _ _ _ _ ih => ih)
    (malloc := fun _ _ _ _ _ _ _ _ ih => ih)
    (exhausted := fun _ _ _ _ d w he => by rcases he with he | he <;> cases he)
    (call := fun _ _ _ _ _ _ ih => ih)
    (callHalt := fun _ _ _ ih => ih)
    (goto := fun hb he hbody _ _ _ ih hf hk => ih hf fun ks hok =>
      EnvKnown.body hok (List.mem_of_find?_eq_some hb) (fun _ hs => hs) hbody
        (EnvKnown.enter hok (List.mem_of_find?_eq_some hb) he (hk ks hok)))
    (ret := fun _ _ _ _ _ _ _ => trivial)
    (halt := fun {f} {env} {env₁} {env₂} {prev} {id} {st} {st₂} {b} {o} hb he hbody ht _ hf hk d w hout => by
      have hbm := List.mem_of_find?_eq_some hb
      have htail := deployTail_block hd hf hbm
      unfold HBlock.tailOf at htail
      split at htail
      · next a l heq =>
        split at htail
        · next a' l' n k off' size' hap hl =>
          rw [hsym, Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          split at htail
          · next hc =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            have hk' : k = K := by
              rcases htail with h | h <;> simp at h
              exact h
            subst hk'
            rcases hout with rfl | rfl
            · rw [heq] at ht; exact absurd ht stepTerm_not_ok
            · exact appends_stop hc.2 hbm hap (by simp) (by simp) (by simp) hc.1
                (EnvKnown.enter hc.2 hbm he (hk _ hc.2)) hbody ht
          · rcases htail with h | h <;> cases h
        · rcases htail with h | h <;> cases h
      · next t hne heq =>
        split at htail
        · next hn =>
          rcases hout with rfl | rfl
          · rw [heq] at ht; exact absurd ht stepTerm_not_ok
          · rw [heq] at ht; exact absurd ht (stepTerm_noStop hn)
        · rcases htail with h | h <;> cases h
      · next o' l' heq =>
        split at htail
        · next hr =>
          have hk' : 0 = K := by
            rcases htail with h | h <;> simp at h
            exact h
          subst hk'
          obtain ⟨a, l, ta, tl, pre, hrc, hne, hbd⟩ := returnsSym_spec hr
          rw [hbd] at hbody
          obtain ⟨ha, hl⟩ := execBody_symTail hsym hne hbody
          rw [hrc] at ht
          simp only [stepTerm, evalOp, ha, hl, H.Val.isScalar, Bool.and_self, ite_true, TRes.halt.injEq] at ht
          rcases hout with rfl | rfl
          · simp at ht
          · simp only [Outcome.ends.injEq, Except.error.injEq, Exit.stop.injEq] at ht
            exact ⟨.empty, by rw [← ht.1, ByteArray.append_empty]; rfl, rfl⟩
        · rcases htail with h | h <;> cases h
      · next a b heq =>
        rw [heq] at ht
        rcases hout with rfl | rfl
        · exact absurd ht stepTerm_revertWord.1
        · exact absurd ht stepTerm_revertWord.2
      · next a heq =>
        rw [heq] at ht
        rcases hout with rfl | rfl
        · exact absurd ht stepTerm_revertBareWord.1
        · exact absurd ht stepTerm_revertBareWord.2
      · rcases htail with h | h <;> cases h)
    (bodyHalt := fun _ _ _ ih _ _ => ih)
    (mk := fun hf _ hp _ ih => ih (List.mem_of_find?_eq_some hf) fun _ hok => EnvKnown.entry hok hp)
    h

/-- Every run of H's init section that `deployTail` accepts with `K` and that stops returns the code at the symbol
    followed by `K` bytes. -/
theorem deploy_stop_data {h : H.Object} {sym : String} {off size K : Nat}
    (hd : h.init.deployTail sym = some K) (hsym : h.init.symbols.lookup sym = some (off, size))
    {args : ByteArray} {I : ExecutionEnv} {w : World} {out : Outcome}
    (hr : h.Deploy args I w out) : StopsWithTail (I.code.readWithPadding off size) K out :=
  func_stops hd hsym hr

/-! ## Slice 1 with the deployed code -/

/-- The init bytes embed the runtime bytes at the runtime section's symbol (`embedsRuntime`), H's init section returns
    the code there followed by `K` bytes (`HSection.deployTail`), and the runtime bytes and `K` bytes are fewer than
    `2 ^ 256`: `some K`. -/
def _root_.Fe.Sonatina.Sidecar.deployTail (s : Sidecar) (h : H.Object) : Option Nat :=
  if s.embedsRuntime then
    (s.runtimeSym.bind h.init.deployTail).filter fun K => decide ((s.code "runtime").size + K < 2 ^ 256)
  else none

theorem _root_.Fe.Sonatina.Sidecar.deployTail_embeds {s : Sidecar} {h : H.Object} {K : Nat}
    (hd : s.deployTail h = some K) : s.embedsRuntime = true := by
  unfold Sidecar.deployTail at hd
  split at hd
  · next he => exact he
  · cases hd

theorem _root_.Fe.Sonatina.Sidecar.deployTail_size {s : Sidecar} {h : H.Object} {K : Nat}
    (hd : s.deployTail h = some K) : (s.code "runtime").size + K < 2 ^ 256 := by
  unfold Sidecar.deployTail at hd
  split at hd
  · obtain ⟨-, hK⟩ := Option.filter_eq_some_iff.mp hd
    simpa using hK
  · cases hd

/-- The section that `placeSec` accepts has H's section's symbols. -/
theorem placeSec_symbols {t : Sidecar} {hs : HSection} {name : String} {rec : Record}
    (hp : placeSec t hs name rec = true) : (t.section? name).map (·.symbols) = some hs.symbols := by
  unfold placeSec at hp
  split at hp
  · cases hp
  · split at hp
    · cases hp
    · split at hp
      · cases hp
      · next code hcode =>
        split at hp
        · cases hp
        · simp only [Bool.and_eq_true, beq_iff_eq] at hp
          rw [hcode, Option.map_some, hp.1.1.2]

/-- `asLowered` keeps each section's symbols. -/
theorem asLowered_symbols (s : Sidecar) (n : String) :
    (s.asLowered.section? n).map (·.symbols) = (s.section? n).map (·.symbols) := by
  simp only [Sidecar.asLowered, Sidecar.lowered, withMachine_section?, Option.map_map]
  congr 1
  funext c
  simp only [Function.comp]
  split <;> split <;> rfl

/-- With `placeCheck` and `deployTail`, every run of H's init section on code that starts with the init bytes that
    returns or stops does so with the runtime bytes followed by `K` bytes. -/
theorem deploy_runtime {s : Sidecar} {h : H.Object} {rr ri : Record}
    (hp : s.placeCheck h rr ri = true) {K : Nat} (hd : s.deployTail h = some K) {args : ByteArray}
    {I : ExecutionEnv} {w : World} {out : Outcome} (hI : I.code = s.code "init" ++ args)
    (hr : h.Deploy args I w out) : StopsWithTail (s.code "runtime") K out := by
  unfold Sidecar.deployTail at hd
  split at hd
  · next he =>
    obtain ⟨hd, -⟩ := Option.filter_eq_some_iff.mp hd
    obtain ⟨off, size, hat, hread⟩ := embedsRuntime_read he
    unfold Sidecar.runtimeAt at hat
    cases hsym : s.runtimeSym with
    | none => rw [hsym] at hd; cases hd
    | some sym =>
      rw [hsym] at hat hd
      simp only [Option.bind_some] at hat hd
      simp only [Sidecar.placeCheck, Bool.and_eq_true] at hp
      have hsy := placeSec_symbols hp.1.2
      rw [asLowered_symbols] at hsy
      rw [hsy, Option.getD_some] at hat
      have := deploy_stop_data hd hat hr
      rwa [hI, hread] at this
  · cases hd

/-- Slice 1 with the deployed code: under `slice1_sound`'s hypotheses and `deployTail`, the runtime bytes refine the
    handover object, and on every deployment by the init bytes, the bytes run out of gas or of stack, or, under the
    call's real feed, some run of H's init section is `ub` or `exhausted` or ends as the bytes do, and returns or stops,
    if it does, with the runtime bytes followed by `K` bytes. -/
theorem slice1_deploy_runtime {s : Sidecar} {h : H.Object} {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h rr ri = true) {K : Nat} (hd : s.deployTail h = some K) :
    RefinesOnH .P1 (s.code "runtime") h CalldataFits ∧
      ∀ σ σ₀ g A I args, I.code = s.code "init" ++ args → OwnerExists σ I → I.perm = true →
        CalldataFits I →
        Exhausted (Ξ σ σ₀ g A I) ∨
          ∃ feed, RealFeed σ σ₀ g A I feed ∧ ∃ out, h.Deploy args I (World.init σ A feed) out ∧
            StopsWithTail (s.code "runtime") K out ∧
            (out = .ub ∨ out = .exhausted ∨
              ∃ r, out = .ends r ∧ Agrees .P1 (Ξ σ σ₀ g A I) (some r)) := by
  obtain ⟨hR, hD⟩ := slice1_sound hv hc hp
  refine ⟨hR, fun σ σ₀ g A I args hI ho hperm hcf => ?_⟩
  rcases hD σ σ₀ g A I args trivial hI ho hperm hcf with hx | ⟨feed, hreal, out, hout, hag⟩
  · exact .inl hx
  · exact .inr ⟨feed, hreal, out, hout, deploy_runtime hp hd hI hout, hag⟩

/-- A deployment by the init bytes that succeeds returns the runtime bytes followed by `K` bytes as the code, unless,
    under the call's real feed, H's init section has a run that is `ub` or `exhausted`. -/
theorem slice1_deploy_code {s : Sidecar} {h : H.Object} {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h rr ri = true) {K : Nat} (hd : s.deployTail h = some K)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (h.Deploy args I (World.init σ A feed) .ub ∨
        h.Deploy args I (World.init σ A feed) .exhausted) := by
  rcases (slice1_deploy_runtime hv hc hp hd).2 σ σ₀ g A I args hI ho hperm hcf with
    hex | ⟨feed, hreal, out, hout, hstop, hcase⟩
  · rcases hex with hex | hex <;> rw [hx] at hex <;> cases hex
  rcases hcase with rfl | rfl | ⟨r, rfl, hag⟩
  · exact .inr ⟨feed, hreal, .inl hout⟩
  · exact .inr ⟨feed, hreal, .inr hout⟩
  · left
    rcases r with e | ⟨d, w⟩
    · cases e with
      | stop d w =>
        obtain ⟨_, _, he, -⟩ := hag
        rw [hx] at he
        cases he
        exact hstop _ _ (.inr rfl)
      | revert => obtain ⟨_, _, he, -⟩ := hag; rw [hx] at he; cases he
      | panic => obtain ⟨_, _, he, -⟩ := hag; rw [hx] at he; cases he
      | _ => simp only [Agrees] at hag; rw [hx] at hag; cases hag
    · obtain ⟨_, _, he, -⟩ := hag
      rw [hx] at he
      cases he
      exact hstop _ _ (.inl rfl)

end Fe.Sonatina.Stage3.Place
