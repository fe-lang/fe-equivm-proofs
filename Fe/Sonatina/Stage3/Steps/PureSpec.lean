import Fe.Sonatina.Stage3.Steps.DefFacts
import Fe.Sonatina.Stage3.Steps.FoldRules
import Fe.Sonatina.Cfg.PtrAgree
import Fe.Sonatina.Cfg.InjWFrame2
import Fe.Sonatina.Stage3.Steps.PureSpecCheck

/-!
# The definitions of the pure statements (`s3/gvn` stage G2; shared with the range client, `s3/rangerel`)

`pureOne`: the instructions of `HInst.Pure` that give one value and do not read the execution environment.  `aggOne`: `agg.make` and
`extract_value` with an immediate index, whose value is a function of their operands' values and the context's struct types alone (the
module before `obj_lower`, `s4/passes/DIAG-MODVALUE.md`, GV-AGG).  `refOne`: the address computations `obj.proj`, `obj.index`,
`const.ref`, `const.index`, which read the words of their indices besides (GV-REF).  `pureCls` is the three together: the instructions
GVN numbers (`Gvn.lean`, `GvnPrune.lean`).  `pureOne` is not widened: LICM reads it.

`pureSpec` is the `DefFacts.DefSpec` of the statements of one result with a `pureCls` instruction: the value at a state is `stepInst`'s
(`pureVal`), the same at a later state of a run where the environment is valid (`stab`, from `H.stepInst_pure_agree`: the word of a
pointer into an existing block does not change; an `aggOne` instruction reads no state, `stepInst_aggOne_rebase`; a `refOne` one only
words of valid values, `stepInst_refOne_rebase`).  A client of the alias
layer at `SimInv.eqSubV` carries `DefPoint pureSpec`: wherever such a statement's result is in scope, it holds the value of its
instruction now.  GVN's client reads it to merge statements (`Gvn.lean`), the range client to read a comparison's operand off its
definition (`RangeRel.lean`); a client that reads only `pureOne` definitions carries the `aggOne` facts along unread.
-/

namespace Fe.Sonatina.Stage3.Place.Gvn

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec)

theorem pureOne_pure {i : HInst} (h : pureOne i = true) : i.Pure := by
  cases i with
  | base i => cases i <;> simp [pureOne] at h <;> exact trivial
  | truncNuw _ _ | bswap _ => exact trivial
  | _ => simp [pureOne] at h

/-- `stepInst` of a `pureOne` instruction does not read the execution environment. -/
theorem stepInst_pureOne_env {c : H.Ctx} {I I' : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst}
    (h : pureOne i = true) : H.stepInst c I e st i = H.stepInst c I' e st i := by
  cases i with
  | base i => cases i <;> simp [pureOne] at h <;> rfl
  | truncNuw _ _ | bswap _ => rfl
  | _ => simp [pureOne] at h

/-- A `pureOne` instruction that goes on gives one value and keeps the state. -/
theorem stepInst_pureOne_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {i : HInst} {vals : List H.Val}
    (h : pureOne i = true) (hi : H.stepInst c I e st i = .ok vals st') : ∃ w, vals = [w] ∧ st' = st := by
  cases i with
  | base i =>
    cases i <;> simp [pureOne] at h <;> simp only [H.stepInst] at hi <;> (repeat' split at hi) <;>
      first | (cases hi; exact ⟨_, rfl, rfl⟩) | cases hi
  | truncNuw _ _ | bswap _ =>
    simp only [H.stepInst] at hi
    (repeat' split at hi) <;> first | (cases hi; exact ⟨_, rfl, rfl⟩) | cases hi
  | _ => simp [pureOne] at h

/-- An `aggOne` instruction reads no state: at another state it gives the same result, its values with that state. -/
theorem stepInst_aggOne_rebase {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {i : HInst} (h : aggOne i = true) :
    H.stepInst c I e st₁ i = (H.stepInst c I e st i).rebase st₁ := by
  cases i <;> simp only [aggOne, reduceCtorEq] at h <;> simp only [H.stepInst] <;> (repeat' split) <;> rfl

/-- The words of the values a list of operands evaluates to, at a valid environment, are the same at a later state of the run. -/
theorem word_mapM_stable {e : HEnv} {st st₁ : H.State} (hV : EnvValid st.blocks.size e) (hext : st.Ext st₁) :
    ∀ (os : List Operand) (vs : List H.Val), os.mapM (H.evalOp e) = some vs → ∀ v ∈ vs, st₁.word v = st.word v
  | [], vs, h, v, hv => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    cases hv
  | o :: os, vs, h, v, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases ho : H.evalOp e o with
    | none => simp [ho] at h
    | some x =>
      cases hr : os.mapM (H.evalOp e) with
      | none => simp [ho, hr] at h
      | some xs =>
        simp only [ho, hr, Option.bind_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hv with rfl | hv
        · exact H.word_stable hext rfl (evalOp_valid hV ho)
        · exact word_mapM_stable hV hext os xs hr v hv

/-- A `refOne` instruction at a later state of the run, where the environment is valid: the same result, its values with that state
    (the words it reads, of valid values, do not change). -/
theorem stepInst_refOne_rebase {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {i : HInst} (h : refOne i = true)
    (hV : EnvValid st.blocks.size e) (hext : st.Ext st₁) :
    H.stepInst c I e st₁ i = (H.stepInst c I e st i).rebase st₁ := by
  have hw : ∀ {o : Operand} {v : H.Val}, H.evalOp e o = some v → st₁.word v = st.word v := fun hv =>
    H.word_stable hext rfl (evalOp_valid hV hv)
  have hg : ∀ (ty : Ty) (is : List H.Val), (∀ x ∈ is, st₁.word x = st.word x) →
      gepOffset c.structs st₁.word ty is = gepOffset c.structs st.word ty is := fun ty is h =>
    MemLeg.gepOffset_congr c.structs is ty h
  cases i <;> simp only [refOne, reduceCtorEq] at h
  · rename_i baseTy base idxs
    simp only [H.stepInst]
    cases hb : H.evalOp e base <;> cases his : idxs.mapM (H.evalOp e) <;> try rfl
    rename_i b is
    have hgo := hg (.ptr baseTy) (.int 256 0 :: is) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact word_mapM_stable hV hext idxs is his x hx
    simp only [hgo]
    repeat' split
    all_goals first | rfl | simp_all [IRes.rebase]
  · rename_i baseTy base idx
    simp only [H.stepInst]
    cases hb : H.evalOp e base <;> cases hi : H.evalOp e idx <;> try rfl
    rename_i b i
    have hgo := hg (.ptr baseTy) [.int 256 0, i] fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · rw [List.mem_singleton.mp hx]; exact hw hi
    simp only [hgo, hw hi, hw hb]
    repeat' split
    all_goals first | rfl | simp_all [IRes.rebase]
  · simp only [H.stepInst]
    repeat' split
    all_goals first | rfl | simp_all [IRes.rebase]
  · rename_i baseTy base idx
    simp only [H.stepInst]
    cases hi : H.evalOp e idx
    · repeat' split
      all_goals first | rfl | simp_all [IRes.rebase]
    · have hwi := hw hi
      repeat' split
      all_goals first | rfl | simp_all [IRes.rebase]

/-- `stepInst` of a `pureCls` instruction does not read the execution environment. -/
theorem stepInst_pureCls_env {c : H.Ctx} {I I' : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst}
    (h : pureCls i = true) : H.stepInst c I e st i = H.stepInst c I' e st i := by
  simp only [pureCls, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact stepInst_pureOne_env h
  · cases i <;> simp only [aggOne, reduceCtorEq] at h <;> rfl
  · cases i <;> simp only [refOne, reduceCtorEq] at h <;> rfl

/-- A `pureCls` instruction that goes on gives one value and keeps the state. -/
theorem stepInst_pureCls_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {i : HInst} {vals : List H.Val}
    (h : pureCls i = true) (hi : H.stepInst c I e st i = .ok vals st') : ∃ w, vals = [w] ∧ st' = st := by
  simp only [pureCls, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact stepInst_pureOne_ok h hi
  · cases i <;> simp only [aggOne, reduceCtorEq] at h <;> simp only [H.stepInst] at hi <;> (repeat' split at hi) <;>
      first | (cases hi; exact ⟨_, rfl, rfl⟩) | cases hi
  · cases i <;> simp only [refOne, reduceCtorEq] at h <;> simp only [H.stepInst] at hi <;> (repeat' split at hi) <;>
      first | (cases hi; exact ⟨_, rfl, rfl⟩) | cases hi

/-- A `pureOne` statement that gives values: what `stepInst` gives. -/
theorem stepInst_of_hstep {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    (hp : pureOne s.inst = true) (h : HStep c I e st s (.ok vals st')) : H.stepInst c I e st s.inst = .ok vals st' := by
  cases h with
  | ok hi => exact hi
  | alloca hs => rw [hs] at hp; simp [pureOne] at hp
  | objAlloc hs => rw [hs] at hp; simp [pureOne] at hp
  | malloc hs => rw [hs] at hp; simp [pureOne] at hp

/-- The value a `pureOne` instruction gives at an environment and a state (`stepInst`'s, whatever the execution environment:
    `stepInst_pureOne_env`). -/
def pureVal (c : H.Ctx) (e : HEnv) (st : H.State) (i : HInst) : Option H.Val :=
  match H.stepInst c default e st i with
  | .ok [w] _ => some w
  | _ => none

/-- The value of a binary operation: `binVal` of its operands' values. -/
theorem pureVal_bin {c : H.Ctx} {e : HEnv} {st : H.State} {op : BinOp} {a b : Operand} {Y : H.Val}
    (h : pureVal c e st (.base (.bin op a b)) = some Y) :
    ∃ X B, H.evalOp e a = some X ∧ X.isScalar = true ∧ H.evalOp e b = some B ∧ H.binVal st op X B = some Y := by
  unfold pureVal at h
  split at h
  · rename_i w st₁ hi
    obtain ⟨x, y, v, hx, hxs, hy, -, hv, hvals, -⟩ := (FoldRules.stepInst_bin_ok (c := c) (I := default)).mp hi
    obtain rfl := (List.singleton_inj.mp hvals)
    cases h
    exact ⟨x, y, hx, hxs, hy, hv⟩
  · cases h

/-- The statements of `pureSpec`: one result, a `pureCls` instruction (written out, so that a proof that a `pureOne` statement is one
    closes by `simp` with `pureOne` alone). -/
def pureSupp (s : HStmt) : Bool :=
  match s.dsts with
  | [_] => pureOne s.inst || aggOne s.inst || refOne s.inst
  | _ => false

theorem pureSupp_spec {s : HStmt} (h : pureSupp s = true) : (∃ t ty, s.dsts = [(t, ty)]) ∧ pureCls s.inst = true := by
  unfold pureSupp at h
  split at h
  · next d hd =>
    obtain ⟨t, ty⟩ := d
    exact ⟨⟨t, ty, hd⟩, h⟩
  · cases h

/-- A statement of one result with a `pureCls` instruction is one of `pureSpec`'s. -/
theorem pureSupp_of {s : HStmt} {t : Nat} {ty : Ty} (hd : s.dsts = [(t, ty)]) (h : pureCls s.inst = true) : pureSupp s = true := by
  simp only [pureSupp, hd]
  exact h

/-- `pureVal` of a `pureCls` instruction is the same at a later state of a run, where the environment is valid. -/
theorem pureVal_stab {c : H.Ctx} {e : HEnv} {st st₁ : H.State} {i : HInst} (hp : pureCls i = true)
    (hV : EnvValid st.blocks.size e) (hext : st.Ext st₁) : pureVal c e st₁ i = pureVal c e st i := by
  unfold pureVal
  simp only [pureCls, Bool.or_eq_true] at hp
  rcases hp with (hp | hp) | hp
  · rw [H.stepInst_pure_agree hext (pureOne_pure hp) (fun _ _ _ hv => evalOp_valid hV hv) (fun _ _ => rfl)]
    rcases H.stepInst c default e st i with ⟨_ | ⟨_, _ | ⟨_, _⟩⟩, _⟩ | _ | _ | _ <;> rfl
  · rw [stepInst_aggOne_rebase (st := st) hp]
    rcases H.stepInst c default e st i with ⟨_ | ⟨_, _ | ⟨_, _⟩⟩, _⟩ | _ | _ | _ <;> rfl
  · rw [stepInst_refOne_rebase hp hV hext]
    rcases H.stepInst c default e st i with ⟨_ | ⟨_, _ | ⟨_, _⟩⟩, _⟩ | _ | _ | _ <;> rfl

/-- The definitions of the `pureCls` statements: the value at a state is `stepInst`'s, and it is the same at a later state of a run
    where the environment is valid (`pureVal_stab`: the word of a pointer into an existing block does not change, and an `aggOne`
    instruction reads no state). -/
def pureSpec (c : H.Ctx) : DefSpec c where
  supp := pureSupp
  val s e st := pureVal c e st s.inst
  Q _ := True
  single h := (pureSupp_spec h).1
  run {I e st st' s vals} h _ hs := by
    have hp := (pureSupp_spec h).2
    cases hs with
    | ok hi =>
      obtain ⟨w, hw, -⟩ := stepInst_pureCls_ok hp hi
      subst hw
      refine ⟨w, ?_, rfl⟩
      show pureVal c e st s.inst = some w
      unfold pureVal
      rw [stepInst_pureCls_env (I' := I) hp, hi]
    | alloca hs' => rw [hs'] at hp; simp [pureCls, pureOne, aggOne, refOne] at hp
    | objAlloc hs' => rw [hs'] at hp; simp [pureCls, pureOne, aggOne, refOne] at hp
    | malloc hs' => rw [hs'] at hp; simp [pureCls, pureOne, aggOne, refOne] at hp
  agree {s e e' st} _ hn := by
    have h := Cfg.stepInst_mapOps c default st (fun o => o) (e₁ := e') (e₂ := e) s.inst fun o ho => by
      cases o with
      | imm _ _ => rfl
      | var x => exact hn (.var x) ho x (by simp [Operand.ids])
    rw [Cfg.hinst_mapOps_id] at h
    show pureVal c e' st s.inst = pureVal c e st s.inst
    unfold pureVal
    rw [h]
  stab h hV hext := pureVal_stab (pureSupp_spec h).2 hV hext

theorem pureSpec_not_call {c : H.Ctx} {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as))
    (h : (pureSpec c).supp s = true) : False := by
  have := (pureSupp_spec h).2
  rw [hsi] at this
  simp [pureCls, pureOne, aggOne, refOne] at this

/-- `pureVal` reads the environment at the operands only. -/
theorem pureVal_agree {c : H.Ctx} {e e' : HEnv} {st : H.State} {i : HInst}
    (h : ∀ y, Operand.var y ∈ i.ops → e'[y]? = e[y]?) : pureVal c e' st i = pureVal c e st i := by
  have hs := Cfg.stepInst_mapOps c default st (fun o => o) (e₁ := e') (e₂ := e) i fun o ho => by
    cases o with
    | imm _ _ => rfl
    | var x => exact h x ho
  rw [Cfg.hinst_mapOps_id] at hs
  unfold pureVal
  rw [hs]

/-- A `pureCls` instruction whose `pureVal` is `w` steps to `[w]`, keeping the state. -/
theorem stepInst_of_pureVal {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst} {w : H.Val}
    (hp : pureCls i = true) (h : pureVal c e st i = some w) : H.stepInst c I e st i = .ok [w] st := by
  unfold pureVal at h
  rw [stepInst_pureCls_env (I' := I) hp] at h
  split at h
  · rename_i w' st₁ hi
    cases h
    obtain ⟨-, -, rfl⟩ := stepInst_pureCls_ok hp hi
    exact hi
  · cases h

/-! ## Frame-invariant EVM environment reads -/

/-- The word a frame-invariant EVM read yields, as a function of `ExecutionEnv`, the op, and its
    word arguments (independent of `World`). -/
def frameInvWord (I : ExecutionEnv) (op : EvmOp) (args : List UInt256) : Option UInt256 :=
  match op, args with
  | .address, [] => some (UInt256.ofNat I.codeOwner.val)
  | .origin, [] => some (UInt256.ofNat I.sender.val)
  | .caller, [] => some (UInt256.ofNat I.source.val)
  | .callValue, [] => some I.weiValue
  | .calldataSize, [] => some (UInt256.ofNat I.calldata.size)
  | .codeSize, [] => some (UInt256.ofNat I.code.size)
  | .gasPrice, [] => some (UInt256.ofNat I.gasPrice)
  | .blockHash, [n] =>
      some (if I.header.number ≤ n.toNat ∨ n.toNat + 256 < I.header.number then ⟨0⟩
        else (I.blocks.map ProcessedBlock.hash).getD n.toNat ⟨0⟩)
  | .coinbase, [] => some (UInt256.ofNat I.header.beneficiary.val)
  | .timestamp, [] => some (UInt256.ofNat I.header.timestamp)
  | .number, [] => some (UInt256.ofNat I.header.number)
  | .prevRandao, [] => some I.header.prevRandao
  | .gasLimit, [] => some (UInt256.ofNat I.header.gasLimit)
  | .chainId, [] => some (UInt256.ofNat Ethereum.chainId)
  | .baseFee, [] => some (Ethereum.basefee I)
  | .blobHash, [i] => some (Ethereum.blobhash I i)
  | .blobBaseFee, [] => some I.getBlobGasprice
  | _, _ => none

theorem evmOp_frameInv_exec {op : EvmOp} (h : frameInvEvmOp op = true) {as : List UInt256}
    (har : op.arity.map (·.1) = some as.length) (I : ExecutionEnv) :
    ∃ v : UInt256, frameInvWord I op as = some v ∧
      ∀ w : World, (op.run as).exec I w = some (.ok ([Fe.Sonatina.word v], w)) := by
  rcases as with _ | ⟨a, _ | ⟨b, as⟩⟩ <;> cases op <;>
    simp_all [frameInvEvmOp, EvmOp.arity, frameInvWord, EvmOp.run, Fe.EVM.selfAddress,
      Fe.EVM.origin, Fe.EVM.caller, Fe.EVM.callvalue, Fe.EVM.calldatasize, Fe.EVM.codesize,
      Fe.EVM.gasprice, Fe.EVM.coinbase, Fe.EVM.timestamp, Fe.EVM.blockNumber, Fe.EVM.prevrandao,
      Fe.EVM.gaslimit, Fe.EVM.chainid, Fe.EVM.basefee, Fe.EVM.blobhash, Fe.EVM.blobbasefee]
  intro w
  by_cases hc : I.header.number ≤ a.toNat ∨ a.toNat + 256 < I.header.number <;>
    simp [Fe.EVM.blockhash, hc]

theorem evmH_frameInv_eq {I : ExecutionEnv} {st : H.State} {op : EvmOp} {vs : List H.Val}
    (h : frameInvEvmOp op = true) (har : op.arity.map (·.1) = some vs.length) :
    ∃ v : UInt256, frameInvWord I op (vs.map st.uword) = some v ∧
      H.evmH I st op vs = .ok [.int 256 v.toNat] st := by
  have hmf : op.memFree = true := by cases op <;> simp_all [frameInvEvmOp, EvmOp.memFree]
  obtain ⟨v, hfw, hv⟩ := evmOp_frameInv_exec h (as := vs.map st.uword) (by simpa using har) I
  refine ⟨v, hfw, ?_⟩
  unfold H.evmH
  simp [har, hmf, H.liftFe, hv st.world, Fe.Sonatina.word, H.ofSonatina]

private theorem mapM_length_eq {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      simp only [hx, Option.bind_some] at h
      cases hxs : xs.mapM f with
      | none => simp [hxs] at h
      | some ys =>
        simp only [hxs, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        simp [mapM_length_eq hxs]

theorem stepInst_frameInv_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State}
    {i : HInst} {vals : List H.Val} (h : frameInvOne i = true)
    (hi : H.stepInst c I e st i = .ok vals st') : ∃ w, vals = [w] ∧ st' = st := by
  cases i with
  | base bi =>
    cases bi with
    | evm op args =>
      simp only [frameInvOne, Bool.and_eq_true, beq_iff_eq] at h
      simp only [H.stepInst] at hi
      cases hmap : args.mapM (H.evalOp e) with
      | none => simp [hmap] at hi
      | some vs =>
        simp only [hmap] at hi
        split at hi
        · have hlen : vs.length = args.length := mapM_length_eq hmap
          obtain ⟨v, -, hev⟩ := evmH_frameInv_eq (I := I) (st := st) h.1 (by rw [h.2, hlen])
          rw [hev] at hi
          cases hi
          exact ⟨_, rfl, rfl⟩
        · cases hi
    | _ => simp [frameInvOne] at h
  | _ => simp [frameInvOne] at h

/-- The value `stepInst` produces at `(c, I, e, st)` when it succeeds with one value. -/
def envVal (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (i : HInst) : Option H.Val :=
  match H.stepInst c I e st i with
  | .ok [w] _ => some w
  | _ => none

theorem envVal_of_pureVal {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst}
    (hp : pureCls i = true) : envVal c I e st i = pureVal c e st i := by
  unfold envVal pureVal
  rw [stepInst_pureCls_env (I' := default) hp]

theorem envVal_agree {c : H.Ctx} {I : ExecutionEnv} {e e' : HEnv} {st : H.State} {i : HInst}
    (h : ∀ y, Operand.var y ∈ i.ops → e'[y]? = e[y]?) : envVal c I e' st i = envVal c I e st i := by
  have hs := Cfg.stepInst_mapOps c I st (fun o => o) (e₁ := e') (e₂ := e) i fun o ho => by
    cases o with
    | imm _ _ => rfl
    | var x => exact h x ho
  rw [Cfg.hinst_mapOps_id] at hs
  unfold envVal
  rw [hs]

theorem stepInst_of_envVal {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst}
    {w : H.Val} (h : frameInvOne i = true) (hv : envVal c I e st i = some w) :
    H.stepInst c I e st i = .ok [w] st := by
  unfold envVal at hv
  split at hv
  · rename_i w' st₁ hi
    cases hv
    obtain ⟨-, -, rfl⟩ := stepInst_frameInv_ok h hi
    exact hi
  · cases hv

private theorem mapM_evalOp_valid {n : Nat} {e : HEnv} (hV : EnvValid n e) :
    ∀ {args : List Operand} {vs : List H.Val}, args.mapM (H.evalOp e) = some vs →
      ∀ v ∈ vs, v.Valid n
  | [], _, h => by cases h; intro _ hv; cases hv
  | o :: args, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases ho : H.evalOp e o with
    | none => simp [ho] at h
    | some v =>
      simp only [ho, Option.bind_some] at h
      cases hrest : args.mapM (H.evalOp e) with
      | none => simp [hrest] at h
      | some vs' =>
        simp only [hrest, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact evalOp_valid hV ho
        · exact mapM_evalOp_valid hV hrest x hx'

theorem envVal_stab {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {i : HInst}
    (hf : frameInvOne i = true) (hV : EnvValid st.blocks.size e) (hext : st.Ext st₁) :
    envVal c I e st₁ i = envVal c I e st i := by
  cases i with
  | base bi =>
    cases bi with
    | evm op args =>
      simp only [frameInvOne, Bool.and_eq_true, beq_iff_eq] at hf
      unfold envVal
      simp only [H.stepInst]
      cases hmap : args.mapM (H.evalOp e) with
      | none => rfl
      | some vs =>
        cases hsc : vs.all H.Val.isScalar with
        | false => simp [hsc]
        | true =>
          simp only [hsc, ↓reduceIte]
          have hlen : vs.length = args.length := mapM_length_eq hmap
          have hval : ∀ v ∈ vs, v.Valid st.blocks.size := mapM_evalOp_valid hV hmap
          have huw : vs.map st₁.uword = vs.map st.uword := by
            refine List.map_congr_left fun v hv => ?_
            simp only [H.State.uword, word_stable hext rfl (hval v hv)]
          obtain ⟨v, hfw, hev⟩ := evmH_frameInv_eq (I := I) (st := st) hf.1 (by rw [hf.2, hlen])
          obtain ⟨v₁, hfw₁, hev₁⟩ := evmH_frameInv_eq (I := I) (st := st₁) hf.1 (by rw [hf.2, hlen])
          rw [huw, hfw] at hfw₁
          obtain rfl := Option.some.inj hfw₁
          rw [hev, hev₁]
    | _ => simp [frameInvOne] at hf
  | _ => simp [frameInvOne] at hf

/-- Statements of one result with a `frameInvOne` instruction. -/
def frameInvSupp (s : HStmt) : Bool :=
  match s.dsts with
  | [_] => frameInvOne s.inst
  | _ => false

theorem frameInvSupp_spec {s : HStmt} (h : frameInvSupp s = true) :
    (∃ t ty, s.dsts = [(t, ty)]) ∧ frameInvOne s.inst = true := by
  unfold frameInvSupp at h
  split at h
  · next d hd =>
    obtain ⟨t, ty⟩ := d
    exact ⟨⟨t, ty, hd⟩, h⟩
  · cases h

theorem frameInvSupp_of {s : HStmt} {t : Nat} {ty : Ty} (hd : s.dsts = [(t, ty)])
    (h : frameInvOne s.inst = true) : frameInvSupp s = true := by
  simp only [frameInvSupp, hd]
  exact h

theorem frameInvSpec_run {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State}
    {s : HStmt} {vals : List H.Val} (h : frameInvSupp s = true)
    (hs : HStep c I e st s (.ok vals st')) : ∃ w, envVal c I e st s.inst = some w ∧ vals = [w] := by
  have hf := (frameInvSupp_spec h).2
  cases hs with
  | ok hi =>
    obtain ⟨w, hw, -⟩ := stepInst_frameInv_ok hf hi
    subst hw
    exact ⟨w, by unfold envVal; rw [hi], rfl⟩
  | alloca hs' => rw [hs'] at hf; simp [frameInvOne] at hf
  | objAlloc hs' => rw [hs'] at hf; simp [frameInvOne] at hf
  | malloc hs' => rw [hs'] at hf; simp [frameInvOne] at hf

theorem frameInvSpec_not_call {s : HStmt} {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) (h : frameInvSupp s = true) : False := by
  have := (frameInvSupp_spec h).2
  rw [hsi] at this
  simp [frameInvOne] at this

/-- `DefSpec` for frame-invariant EVM environment reads at a fixed execution environment `I`.
    Uses `Q := fun _ => False` so `DefPoint`/`DefBlk` and all `DefFacts` transport lemmas apply
    directly while `stepOk` uses `frameInvSpec_run` at the fixed `I`. -/
def frameInvSpec (c : H.Ctx) (I : ExecutionEnv) : DefSpec c where
  supp := frameInvSupp
  val s e st := envVal c I e st s.inst
  Q _ := False
  single h := (frameInvSupp_spec h).1
  run _ hQ _ := hQ.elim
  agree {s e e' st} _ hn := envVal_agree fun x hx => hn (.var x) hx x (by simp [Operand.ids])
  stab h hV hext := envVal_stab (frameInvSupp_spec h).2 hV hext

end Fe.Sonatina.Stage3.Place.Gvn
