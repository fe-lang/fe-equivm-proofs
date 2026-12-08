import Fe.Sonatina.Link2.FoldSound

/-!
# The templates of slice S1 and their soundness (`s4/link2/POC-PLAN.md` §3.4 A1–A6, tip T2b)

Each template takes one N statement and the U instructions the plan says carry it (its range: none or one here), and
checks the pair against the plan's value and root maps (`stmtOk`, a function to `Option`, with the N values defined
and the U values bound before and after it):

- A1 `define v = load (root k) []`, an integer of 256 bits in a whole storage slot: `x = evm_sload vp`, `vp` the U
  parameter that holds the root's slot, `x` fresh and where the plan holds `v`;
- A2 `store (root k) [] ← src`, the same place: `evm_sstore vp ρ(src)`;
- A3 `define v = forward src`: no instruction, `v` held where `src` is;
- A4 `define v = const ()` (unit, an empty tuple or struct): no instruction, `v` held nowhere;
- A5 `define v = const c`, an integer or `bool` the compiler evaluated: no instruction, `v` held as an immediate;
- a fold, `define v = e` of any other expression: no instruction, `v` held as an immediate (or nowhere, erased) of the
  value the evaluator computes for `e` (`Fold.foldP`) from the values U holds as immediates (`known`);
- A6 `return` / `return v` against U's `return` / `return ρ(v)` (`termOk`).

A7, the entry, is `Link2/FuncSim.lean`'s (`enter`).

Soundness (`stmt0_sound`, `stmt1_sound`, `stmt1_exit`, `stmt1_noUb`, `term_sound`): from a spec frame and an H
environment related by `Inv` (`FrameRel` and the checker's bookkeeping), the range's H run gives the statement's spec
steps with `Inv` and `StRel` kept, or an exit the spec makes too (`static`, for a store in a static call); never `ub`.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv stepInst stepTerm bindVals evalOp IRes TRes)

/-! ## The checks -/

/-- Two U operands are the same. -/
def opEq : Fe.Sonatina.Operand → Fe.Sonatina.Operand → Bool
  | .var a, .var b => a == b
  | .imm a x, .imm b y => a == b && x == y
  | _, _ => false

theorem opEq_eq {a b : Fe.Sonatina.Operand} (h : opEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [opEq]

/-- U holds the N value `v` as `o` (nowhere, for `none`). -/
def valIs (r : FnRec) (v : ValueId) (o : Option Fe.Sonatina.Operand) : Bool :=
  match r.val v, o with
  | none, none => true
  | some a, some b => opEq a b
  | _, _ => false

theorem valIs_eq {r : FnRec} {v : ValueId} {o : Option Fe.Sonatina.Operand} (h : valIs r v o = true) :
    r.val v = o := by
  unfold valIs at h
  cases hv : r.val v with
  | none =>
    cases o with
    | none => rfl
    | some b => simp [hv] at h
  | some a =>
    cases o with
    | none => simp [hv] at h
    | some b => simp only [hv] at h; exact congrArg some (opEq_eq h)

/-- The signedness of `ty`, if it is an integer type of 256 bits. -/
def int256? (P : Program) (ty : TypeId) : Option Bool :=
  match P.types[ty]? with
  | some info =>
    match info.kind with
    | .int bits sg => if bits = 256 then some sg else none
    | _ => none
  | none => none

theorem int256?_some {P : Program} {ty : TypeId} {sg : Bool} (h : int256? P ty = some sg) :
    ∃ info, P.types[ty]? = some info ∧ info.kind = .int 256 sg := by
  unfold int256? at h
  split at h
  · next info hi =>
    split at h
    · next bits sg' hk =>
      split at h
      · next hb => cases h; subst hb; exact ⟨info, hi, hk⟩
      · cases h
    · cases h
  · cases h

/-- The root `k` is a whole-slot place in storage that U holds as the parameter value `vp`: `p`. -/
def storageRoot (P : Program) (b : Body) (r : FnRec) (k : RootId) : Option Nat :=
  match r.root k, b.roots[k]? with
  | some (.param p), some info =>
    if info.space = .storage ∧ pinnedSpace P info.ty .storage = .storage then some p else none
  | _, _ => none

theorem storageRoot_some {P : Program} {b : Body} {r : FnRec} {k : RootId} {p : Nat}
    (h : storageRoot P b r k = some p) :
    ∃ info, r.root k = some (.param p) ∧ b.roots[k]? = some info ∧ info.space = .storage ∧
      pinnedSpace P info.ty .storage = .storage := by
  unfold storageRoot at h
  split at h
  · next p' info hr hi =>
    split at h
    · next hc => cases h; exact ⟨info, hr, hi, hc.1, hc.2⟩
    · cases h
  · cases h

/-- A1: `define v = load (root k) []` of a 256-bit integer in storage, carried by `x = evm_sload vp`. -/
def loadOk (P : Program) (b : Body) (r : FnRec) (dN : List ValueId) (dU : List Nat) (v : ValueId) (place : IR.Place) :
    List HStmt → Option (List ValueId × List Nat)
  | [⟨[(x, .int bits)], .base (.evm .sload [.var p])⟩] =>
    match place.base, int256? P place.ty, valClass P b v with
    | .root k, some sg, some (.word wbits sg') =>
      if bits = 256 ∧ wbits = 256 ∧ sg' = sg ∧ place.path.isEmpty = true ∧ v < b.values.size ∧ x ∉ dU ∧
          valIs r v (some (.var x)) = true ∧ storageRoot P b r k = some p then
        some (v :: dN, x :: dU)
      else none
    | _, _, _ => none
  | _ => none

/-- A2: `store (root k) [] ← src` of a 256-bit integer in storage, carried by `evm_sstore vp ρ(src)`. -/
def storeOk (P : Program) (b : Body) (r : FnRec) (dN : List ValueId) (dU : List Nat) (place : IR.Place)
    (op : Operand) : List HStmt → Option (List ValueId × List Nat)
  | [⟨[], .base (.evm .sstore [.var p, o])⟩] =>
    match place.base, int256? P place.ty, valClass P b op.value with
    | .root k, some _, some (.word wbits _) =>
      if wbits = 256 ∧ place.path.isEmpty = true ∧ op.value ∈ dN ∧ valIs r op.value (some o) = true ∧
          storageRoot P b r k = some p then
        some (dN, dU)
      else none
    | _, _, _ => none
  | _ => none

/-- U holds the N values `v` and `u` the same way. -/
def valEq (r : FnRec) (v u : ValueId) : Bool :=
  match r.val v, r.val u with
  | none, none => true
  | some a, some b => opEq a b
  | _, _ => false

theorem valEq_eq {r : FnRec} {v u : ValueId} (h : valEq r v u = true) : r.val v = r.val u := by
  unfold valEq at h
  cases hv : r.val v with
  | none =>
    cases hu : r.val u with
    | none => rfl
    | some b => simp [hv, hu] at h
  | some a =>
    cases hu : r.val u with
    | none => simp [hv, hu] at h
    | some b => simp only [hv, hu] at h; exact congrArg some (opEq_eq h)

/-- A3: `define v = forward src`, carried by nothing: `v` held where `src` is, of the same class. -/
def forwardOk (P : Program) (b : Body) (r : FnRec) (dN : List ValueId) (dU : List Nat) (v : ValueId)
    (op : Operand) : Option (List ValueId × List Nat) :=
  if op.value ∈ dN ∧ v < b.values.size ∧ (valClass P b v).isSome = true ∧
      valClass P b v = valClass P b op.value ∧ valEq r v op.value = true then
    some (v :: dN, dU)
  else none

/-- A4, A5: the constant `cv` as U holds the value `v` it defines. -/
def constRel (P : Program) (b : Body) (r : FnRec) (v : ValueId) : ConstValue → Bool
  | .unit => valClass P b v == some .erased && valIs r v none
  | .tuple _ elems | .struct _ elems => elems.isEmpty && valClass P b v == some .erased && valIs r v none
  | .int ty n =>
    match intTy? P ty, valClass P b v with
    | some t, some (.word bits sg) =>
      t.fits n.val && bits == t.bits && sg == t.signed && bits != 1 &&
        valIs r v (some (.imm t.bits (t.pattern n.val)))
    | _, _ => false
  | .bool _ c =>
    match valClass P b v with
    | some (.word bits _) => bits == 1 && valIs r v (some (.imm 1 (if c then 1 else 0)))
    | _ => false
  | _ => false

/-- A4, A5: `define v = const c` of a constant the compiler evaluated, carried by nothing. -/
def constOk (P : Program) (b : Body) (r : FnRec) (dN : List ValueId) (dU : List Nat) (v : ValueId) (c : SConst) :
    Option (List ValueId × List Nat) :=
  match constOf? c with
  | some cv => if v < b.values.size ∧ constRel P b r v cv = true then some (v :: dN, dU) else none
  | none => none

/-- The value of the defined N value `u` of a word class that U holds as an immediate: the spec value of that class with
    that bit pattern (`wordValue`). -/
def known (P : Program) (b : Body) (r : FnRec) (dN : List ValueId) (u : ValueId) : Option Value :=
  if u ∈ dN then
    match valClass P b u, r.val u with
    | some (.word bits sg), some (.imm _ x) => if 0 < bits then some (wordValue bits sg x) else none
    | _, _ => none
  else none

/-- U holds the spec value `x` of class `c`, `v`'s, as the plan says: nowhere for an erased value, else as an immediate,
    an integer's bit pattern (a value of its type, of more than one bit) or a `bool`'s `0` or `1` at `i1`. -/
def heldAs (r : FnRec) (v : ValueId) : Class → Value → Bool
  | .erased, _ => valIs r v none
  | .word bits sg, .int n =>
    bits != 1 && (Sem.IntTy.mk bits sg).fits n && valIs r v (some (.imm bits ((Sem.IntTy.mk bits sg).pattern n)))
  | .word bits _, .bool c => bits == 1 && valIs r v (some (.imm 1 (if c then 1 else 0)))
  | _, _ => false

/-- A fold: `define v = e`, carried by nothing, whose value the evaluator computes (`Fold.foldP`) from the values U holds
    as immediates (`known`), held as the plan says (`heldAs`). -/
def foldOk (P : Program) (b : Body) (r : FnRec) (dN : List ValueId) (dU : List Nat) (v : ValueId) (e : Expr) :
    Option (List ValueId × List Nat) :=
  match valClass P b v, Fold.foldP P b (known P b r dN) e with
  | some c, some x => if v < b.values.size ∧ heldAs r v c x = true then some (v :: dN, dU) else none
  | _, _ => none

/-- A1–A5 and folds: the statement `st` against the U instructions `seg` that carry it, with the N values `dN` defined
    and the U values `dU` bound before it: those after it, if a template accepts the pair. -/
def stmtOk (P : Program) (b : Body) (r : FnRec) (dN : List ValueId) (dU : List Nat) (st : Statement)
    (seg : List HStmt) : Option (List ValueId × List Nat) :=
  match st.kind with
  | .define v (.load place _) => loadOk P b r dN dU v place seg
  | .store place op => storeOk P b r dN dU place op seg
  | .define v (.forward op) => if seg.isEmpty then forwardOk P b r dN dU v op else none
  | .define v (.const c) => if seg.isEmpty then constOk P b r dN dU v c else none
  | .define v e => if seg.isEmpty then foldOk P b r dN dU v e else none
  | _ => none

/-- U's return operands are where U holds the returned value. -/
def opsIs : Option Fe.Sonatina.Operand → List Fe.Sonatina.Operand → Bool
  | none, [] => true
  | some a, [o] => opEq a o
  | _, _ => false

/-- A6: the N block's `return` against the U block's terminator. -/
def termOk (P : Program) (b : Body) (r : FnRec) (dN : List ValueId) : Terminator → HTerm → Bool
  | .return none, .base (.ret ops) => r.ret == .erased && ops.isEmpty
  | .return (some op), .base (.ret ops) =>
    decide (op.value ∈ dN) && valClass P b op.value == some r.ret && opsIs (r.val op.value) ops
  | _, _ => false

/-! ## The invariant -/

/-- The spec frame `fr`, at a statement boundary of the body `b`, against the H environment `env`, the N values `dN`
    defined and the U values `dU` bound: `FrameRel`, and what the checker's bookkeeping keeps (each defined value is
    in `dN` and held in `dU` or as an immediate; each root located, a provider's, held by a value of `dU`). -/
structure Inv (G : W) (s : InterpState) (P : Program) (b : Body) (r : FnRec) (fr : Frame) (env : HEnv)
    (dN : List ValueId) (dU : List Nat) : Prop where
  rel : FrameRel G s P r fr env
  body : fr.body = b
  flags : NoFlags b
  envSize : fr.env.size = b.values.size
  defined : ∀ v ∈ dN, ∃ x, fr.env[v]? = some (some x)
  domain : ∀ (v : Nat) (x : Value), fr.env[v]? = some (some x) → v ∈ dN
  rho : ∀ v ∈ dN, ∀ (k : Nat), r.val v = some (.var k) → k ∈ dU
  rootsIn : ∀ (k p : Nat), r.root k = some (.param p) → p ∈ dU
  provider : ∀ (k : Nat) (info : RootInfo), b.roots[k]? = some info → ∃ bd, info.kind = .provider bd
  located : ∀ (k : Nat) (info : RootInfo), b.roots[k]? = some info → ∃ ref, fr.roots[k]? = some (some ref)

/-- An environment that agrees with `env` on `dU` evaluates the operands `dU` holds alike. -/
theorem bind_evalOp_agree {r : FnRec} {v : ValueId} {dU : List Nat} {env env' : HEnv}
    (hrho : ∀ k, r.val v = some (.var k) → k ∈ dU) (hag : ∀ k ∈ dU, env'[k]? = env[k]?) :
    (r.val v).bind (evalOp env') = (r.val v).bind (evalOp env) := by
  cases hv : r.val v with
  | none => rfl
  | some o =>
    cases o with
    | var k => simp [evalOp, hag k (hrho k hv)]
    | imm => rfl

/-- A definition kept by a provider root. -/
theorem setVal_roots_keep {fr : Frame} {v : ValueId} {x : Value} {k : RootId} {ref : Ref} {info : RootInfo}
    {bd : ProviderBinding} (hr : fr.roots[k]? = some (some ref)) (hi : fr.body.roots[k]? = some info)
    (hk : info.kind = .provider bd) : (fr.setVal v x).roots[k]? = some (some ref) := by
  have hz : (fr.roots.zip fr.body.roots)[k]? = some (some ref, info) :=
    Array.getElem?_zip_eq_some.mpr ⟨hr, hi⟩
  simp only [Frame.setVal, Array.getElem?_map, hz, Option.map_some, hk]

/-- `Inv` after `v` is defined as `x`, under an environment `env'` that agrees with `env` on `dU`. -/
theorem Inv.setVal {W : W} {s : InterpState} {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env env' : HEnv}
    {dN : List ValueId} {dU dU' : List Nat} {v : ValueId} {x : Value} {c : Class}
    (h : Inv W s P b r fr env dN dU) (hag : ∀ k ∈ dU, env'[k]? = env[k]?) (hsub : ∀ k ∈ dU, k ∈ dU')
    (hv : v < b.values.size) (hc : valClass P b v = some c) (hx : ValRel W s c x ((r.val v).bind (evalOp env')))
    (hrho : ∀ k, r.val v = some (.var k) → k ∈ dU') :
    Inv W s P b r (fr.setVal v x).succ env' (v :: dN) dU' := by
  obtain ⟨⟨hw, hp, hbr, hss, hvals, hroots⟩, hbody, hf, hsz, hdef, hdom, hrh, hri, hprov, hloc⟩ := h
  have hv' : v < fr.env.size := hsz ▸ hv
  refine ⟨⟨rfl, hp, hbr, hss, ?_, ?_⟩, hbody, hf, by simp [hsz], ?_, ?_, ?_, fun k p h => hsub _ (hri k p h), hprov,
    ?_⟩
  · intro u y hu
    simp only [succ_env, succ_body, setVal_body] at hu ⊢
    by_cases huv : u = v
    · subst huv
      rw [setVal_env_self hv'] at hu
      cases hu
      exact ⟨c, hbody ▸ hc, hx⟩
    · rw [setVal_env_ne huv] at hu
      obtain ⟨c', hc', hr'⟩ := hvals u y hu
      refine ⟨c', hc', ?_⟩
      rwa [bind_evalOp_agree (hrh u (hdom u y hu)) hag]
  · intro k ref hk
    simp only [succ_roots, succ_body, setVal_body] at hk ⊢
    obtain ⟨info, src, hi, hs, hrr⟩ := hroots k ref (setVal_roots hk)
    refine ⟨info, src, hi, hs, ?_⟩
    cases src with
    | param p =>
      simp only [RootRel] at hrr ⊢
      rwa [hag p (hri k p hs)]
    | _ => simp [RootRel] at hrr
  · intro u hu
    simp only [succ_env]
    by_cases huv : u = v
    · subst huv; exact ⟨x, setVal_env_self hv'⟩
    · rw [setVal_env_ne huv]
      exact hdef u (List.mem_of_ne_of_mem huv hu)
  · intro u y hu
    simp only [succ_env] at hu
    by_cases huv : u = v
    · subst huv; exact List.mem_cons_self
    · rw [setVal_env_ne huv] at hu
      exact List.mem_cons_of_mem _ (hdom u y hu)
  · intro u hu k hk
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hrho k hk
    · exact hsub _ (hrh u hu k hk)
  · intro k info hi
    obtain ⟨ref, hr⟩ := hloc k info hi
    obtain ⟨bd, hkd⟩ := hprov k info hi
    exact ⟨ref, by simpa using setVal_roots_keep hr (hbody ▸ hi) hkd⟩

/-- `Inv` at the next statement, nothing defined. -/
theorem Inv.succ {W : W} {s : InterpState} {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {dN : List ValueId} {dU : List Nat} (h : Inv W s P b r fr env dN dU) : Inv W s P b r fr.succ env dN dU := by
  obtain ⟨⟨hw, hp, hbr, hss, hvals, hroots⟩, hbody, hf, hsz, hdef, hdom, hrh, hri, hprov, hloc⟩ := h
  exact ⟨⟨rfl, hp, hbr, hss, hvals, hroots⟩, hbody, hf, hsz, hdef, hdom, hrh, hri, hprov, hloc⟩

/-- The frame of `Inv` at a statement of its block. -/
theorem Inv.atStmt {W : W} {s : InterpState} {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {dN : List ValueId} {dU : List Nat} {blk : Block} {st : Statement} (h : Inv W s P b r fr env dN dU)
    (hb : b.blocks[fr.block]? = some blk) (hs : blk.statements[fr.stmt]? = some st) : AtStmt fr blk st :=
  ⟨h.body ▸ h.flags, h.body ▸ hb, hs, h.rel.1⟩

/-! ## Values -/

theorem valRel_word256 {W : W} {s : InterpState} {sg : Bool} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel W s (.word 256 sg) x h) :
    ∃ n, x = .int n ∧ h = some (.int 256 ((Sem.IntTy.mk 256 sg).pattern n)) := by
  cases x <;> cases h <;> try simp [ValRel] at hr
  all_goals rename_i v; cases v <;> simp [ValRel] at hr
  obtain ⟨rfl, rfl, -⟩ := hr
  exact ⟨_, rfl, rfl⟩

theorem valRel_stateRef {W : W} {s : InterpState} {sp : AddressSpace} {ref : Ref} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel W s (.stateRef sp) (.ref ref) h) : ∃ a, ref = .host sp a none ∧ h = some (.int 256 a) := by
  cases h with
  | none => cases ref <;> simp [ValRel] at hr
  | some v =>
    cases ref <;> cases v <;> simp [ValRel] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    exact ⟨_, rfl, rfl⟩

theorem toNat_lt_pow (u : UInt256) : u.toNat < 2 ^ 256 := u.val.isLt

/-- The bit pattern of the integer a 256-bit word is read as, whatever the signedness either side reads it with. -/
theorem pattern_ofPattern (sg sg' : Bool) {p : Nat} (hp : p < 2 ^ 256) :
    (Sem.IntTy.mk 256 sg').pattern ((Sem.IntTy.mk 256 sg).ofPattern (p % 2 ^ 256)) = p := by
  simp only [Sem.IntTy.pattern, Sem.IntTy.ofPattern, Nat.reducePow] at hp ⊢
  split <;> omega

/-! ## H's instructions of the templates -/

theorem stepInst_sload {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State} {p a : Nat}
    (hp : env[p]? = some (.int 256 a)) :
    stepInst c I env st (.base (.evm .sload [.var p])) =
      .ok [.int 256 (slotWord I st.world.accounts (UInt256.ofNat a)).toNat] st := by
  simp [stepInst, evalOp, hp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity,
    Fe.Sonatina.EvmOp.memFree, Fe.Sonatina.H.liftFe, Fe.Sonatina.EvmOp.run, Fe.EVM.sload,
    Fe.Sonatina.H.ofSonatina, Fe.Sonatina.word, Fe.Sonatina.H.State.uword, Fe.Sonatina.H.State.word,
    Fe.Sonatina.H.Val.word]

/-- The model library's `sstore`: the store into the current contract's account, or `static` under a static call. -/
theorem exec_sstore (I : ExecutionEnv) (w : World) (k v : UInt256) :
    (Fe.EVM.sstore k v).exec I w =
      if I.perm then some (.ok ((), { w with accounts := storeWord I.codeOwner w.accounts k v }))
      else some (.error .static) := by
  by_cases hp : I.perm = true <;> simp [Fe.EVM.sstore, hp]

theorem stepInst_sstore {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {p a y : Nat} {o : Fe.Sonatina.Operand} (hp : env[p]? = some (.int 256 a)) (ho : evalOp env o = some (.int 256 y)) :
    stepInst c I env st (.base (.evm .sstore [.var p, o])) =
      if I.perm then
        .ok [] { st with world := { st.world with
          accounts := storeWord I.codeOwner st.world.accounts (UInt256.ofNat a) (UInt256.ofNat y) } }
      else .exit .static := by
  have hp' : evalOp env (.var p) = some (.int 256 a) := hp
  have hm : [Fe.Sonatina.Operand.var p, o].mapM (evalOp env) = some [.int 256 a, .int 256 y] := by
    simp [List.mapM_cons, hp', ho]
  simp only [stepInst, hm]
  by_cases hperm : I.perm = true <;>
  simp [hperm, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity,
    Fe.Sonatina.EvmOp.memFree, Fe.Sonatina.H.liftFe, Fe.Sonatina.EvmOp.run, exec_sstore,
    Fe.Sonatina.H.State.uword, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]

theorem insert_ne {env : HEnv} {k a : Nat} {v : Fe.Sonatina.H.Val} (h : k ≠ a) :
    (env.insert k v)[a]? = env[a]? := by
  rw [Std.TreeMap.getElem?_insert]
  simp [h]

theorem bindVals_one {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv} {x : Nat}
    {t : Fe.Sonatina.Ty} {v : Fe.Sonatina.H.Val} (h : bindVals structs env [(x, t)] [v] = some env') :
    env' = env.insert x v := by
  unfold bindVals at h
  split at h
  · cases h; rfl
  · cases h

theorem bindVals_nil {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    (h : bindVals structs env [] [] = some env') : env' = env := by
  unfold bindVals at h
  simp at h
  exact h.symm

/-! ## Soundness of the statement templates -/

theorem constValue_empty (P : Program) (host : Fe.Host.Host Env World) {ty : TypeId} {elems : Array ConstValue}
    (h : elems.isEmpty = true) :
    (constValue P host (.tuple ty elems) : InterpM Env World Value) = pure unitValue ∧
      (constValue P host (.struct ty elems) : InterpM Env World Value) = pure unitValue := by
  obtain ⟨l⟩ := elems
  cases l with
  | nil => exact ⟨rfl, rfl⟩
  | cons => simp at h

/-- The integer pattern does not read the signedness. -/
theorem pattern_signed (bits : Nat) (sg sg' : Bool) (n : Int) :
    (Sem.IntTy.mk bits sg).pattern n = (Sem.IntTy.mk bits sg').pattern n := rfl

/-- The value `known` gives is the frame's. -/
theorem known_sound {W : W} {s : InterpState} {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {dN : List ValueId} {dU : List Nat} (hinv : Inv W s P b r fr env dN dU) {u : ValueId} {y : Value}
    (h : known P b r dN u = some y) : fr.env[u]? = some (some y) := by
  unfold known at h
  split at h
  · next hu =>
    split at h
    · next bits sg _ x hcl hval =>
      split at h
      · next hb =>
        cases h
        obtain ⟨y', hy'⟩ := hinv.defined u hu
        obtain ⟨c, hc, hrel⟩ := hinv.rel.2.2.2.2.1 u y' hy'
        rw [hinv.body, hcl] at hc
        cases hc
        rw [hval] at hrel
        obtain ⟨-, rfl⟩ := valRel_word_eq hb hrel
        exact hy'
      · cases h
    · cases h
  · cases h

/-- What `heldAs` checks: the value related to what U holds for it, held in no U value. -/
theorem heldAs_rel {W : W} {s : InterpState} {r : FnRec} {v : ValueId} {c : Class} {x : Value} {env : HEnv}
    (h : heldAs r v c x = true) : ValRel W s c x ((r.val v).bind (evalOp env)) ∧ ∀ k, r.val v ≠ some (.var k) := by
  unfold heldAs at h
  split at h
  · rw [valIs_eq h]
    exact ⟨trivial, fun k hk => by cases hk⟩
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hb1, hf⟩, hvi⟩ := h
    rw [valIs_eq hvi]
    exact ⟨⟨rfl, rfl, hb1, hf⟩, fun k hk => by cases hk⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hvi⟩ := h
    rw [valIs_eq hvi]
    exact ⟨⟨rfl, rfl, rfl⟩, fun k hk => by cases hk⟩
  · cases h

/-- A fold: the statement's spec steps (a call's run through its callee), `Inv` kept, the cells, the world and the H
    environment unchanged. -/
theorem stmt0_fold {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {W : W} {s : InterpState}
    {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {dN dN' : List ValueId} {dU dU' : List Nat} {blk : Block}
    {id v : Nat} {e : Expr} {rest : List Frame} {w : World}
    (hok : foldOk P b r dN dU v e = some (dN', dU')) (hinv : Inv W s P b r fr env dN dU)
    (hat : AtStmt fr blk ⟨id, .define v e⟩) :
    ∃ fr', Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧ fr'.block = fr.block ∧ fr'.stmt = fr.stmt + 1 ∧
      Inv W s P b r fr' env dN' dU' := by
  unfold foldOk at hok
  split at hok
  · next c x hc hx =>
    split at hok
    · next hcond =>
      obtain ⟨hv, hheld⟩ := hcond
      cases hok
      have hfr : Fold.FrOk fr :=
        ⟨hinv.rel.1, hinv.rel.2.1, hinv.rel.2.2.2.1, hinv.rel.2.2.1, hinv.body ▸ hinv.flags⟩
      refine ⟨_, Fold.foldP_steps hat hfr hinv.body (fun u y h => known_sound hinv h) hx (hinv.envSize ▸ hv), rfl,
        rfl, ?_⟩
      obtain ⟨hrel, hnv⟩ := heldAs_rel (W := W) (s := s) (env := env) hheld
      exact Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv hc hrel (fun k hk => absurd hk (hnv k))
    · cases hok
  · cases hok

/-- A statement no U instruction carries (A3, A4, A5, a fold): the spec's steps define its value, `Inv` kept, the H
    environment unchanged. -/
theorem stmt0_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {W : W} {s : InterpState}
    {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {dN dN' : List ValueId} {dU dU' : List Nat} {blk : Block}
    {st : Statement} {rest : List Frame} {w : World}
    (hok : stmtOk P b r dN dU st [] = some (dN', dU')) (hinv : Inv W s P b r fr env dN dU) (hat : AtStmt fr blk st) :
    ∃ fr', Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧ fr'.block = fr.block ∧
      fr'.stmt = fr.stmt + 1 ∧ Inv W s P b r fr' env dN' dU' := by
  obtain ⟨id, kind⟩ := st
  have hsz : ∀ {v : ValueId}, v < b.values.size → v < fr.env.size := fun h => hinv.envSize ▸ h
  cases kind with
  | store place op => simp [stmtOk, storeOk] at hok
  | «end» a => simp [stmtOk] at hok
  | checkIndex => simp [stmtOk] at hok
  | drop => simp [stmtOk] at hok
  | define v e =>
    cases e
    all_goals simp only [stmtOk, loadOk, List.isEmpty_nil, ite_true] at hok
    all_goals try contradiction
    case forward op =>
      simp only [forwardOk] at hok
      split at hok
      · next hc =>
        obtain ⟨hin, hv, hsome, hcl, hveq⟩ := hc
        cases hok
        obtain ⟨x, hx⟩ := hinv.defined _ hin
        refine ⟨_, .single (stepTo_forward P host I hat hx (hsz hv)), rfl, rfl, ?_⟩
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨c', hc', hr'⟩ := hinv.rel.2.2.2.2.1 _ _ hx
        rw [hinv.body, ← hcl, hc] at hc'
        cases hc'
        refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv hc ?_ ?_
        · rwa [valEq_eq hveq]
        · intro k hk
          rw [valEq_eq hveq] at hk
          exact hinv.rho _ hin k hk
      · cases hok
    case const c =>
      simp only [constOk] at hok
      split at hok
      · next cv hcv =>
        split at hok
        · next hcond =>
          obtain ⟨hv, hrel⟩ := hcond
          cases hok
          cases cv with
          | unit =>
            simp only [constRel, Bool.and_eq_true, beq_iff_eq] at hrel
            obtain ⟨hcl, hvi⟩ := hrel
            refine ⟨_, .single <| stepTo_const P host I hat hcv (constValue_unit P host) (hsz hv), rfl, rfl, ?_⟩
            refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv hcl ?_ ?_
            · rw [valIs_eq hvi]; trivial
            · intro k hk; rw [valIs_eq hvi] at hk; cases hk
          | tuple ty elems =>
            simp only [constRel, Bool.and_eq_true, beq_iff_eq] at hrel
            obtain ⟨⟨he, hcl⟩, hvi⟩ := hrel
            refine ⟨_, .single <| stepTo_const P host I hat hcv (constValue_empty P host he).1 (hsz hv), rfl, rfl,
              ?_⟩
            refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv hcl ?_ ?_
            · rw [valIs_eq hvi]; trivial
            · intro k hk; rw [valIs_eq hvi] at hk; cases hk
          | «struct» ty elems =>
            simp only [constRel, Bool.and_eq_true, beq_iff_eq] at hrel
            obtain ⟨⟨he, hcl⟩, hvi⟩ := hrel
            refine ⟨_, .single <| stepTo_const P host I hat hcv (constValue_empty P host he).2 (hsz hv), rfl, rfl,
              ?_⟩
            refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv hcl ?_ ?_
            · rw [valIs_eq hvi]; trivial
            · intro k hk; rw [valIs_eq hvi] at hk; cases hk
          | int ty n =>
            simp only [constRel] at hrel
            split at hrel
            · next t bits sg ht hcl =>
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hrel
              obtain ⟨⟨⟨⟨hf, hb⟩, hsg⟩, hb1⟩, hvi⟩ := hrel
              subst hb hsg
              refine ⟨_, .single <| stepTo_const P host I hat hcv (constValue_int P host ht hf) (hsz hv), rfl,
                rfl, ?_⟩
              refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv hcl ?_ ?_
              · rw [valIs_eq hvi]
                exact ⟨rfl, rfl, hb1, hf⟩
              · intro k hk; rw [valIs_eq hvi] at hk; cases hk
            · cases hrel
          | bool ty cb =>
            simp only [constRel] at hrel
            split at hrel
            · next bits sg hcl =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hrel
              obtain ⟨hb, hvi⟩ := hrel
              subst hb
              refine ⟨_, .single <| stepTo_const P host I hat hcv (constValue_bool P host ty cb) (hsz hv), rfl,
                rfl, ?_⟩
              refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv hcl ?_ ?_
              · rw [valIs_eq hvi]
                exact ⟨rfl, rfl, rfl⟩
              · intro k hk; rw [valIs_eq hvi] at hk; cases hk
            · cases hrel
          | bytes => simp [constRel] at hrel
          | array => simp [constRel] at hrel
          | «enum» => simp [constRel] at hrel
        · cases hok
      · cases hok
    all_goals exact stmt0_fold hok hinv hat

/-- What a statement carried by one U instruction is (A1, A2). -/
theorem stmt1_cases {P : Program} {b : Body} {r : FnRec} {dN dN' : List ValueId} {dU dU' : List Nat}
    {st : Statement} {i : HStmt} (hok : stmtOk P b r dN dU st [i] = some (dN', dU')) :
    (∃ v pty mode x p k sg, st.kind = .define v (.load ⟨.root k, #[], pty⟩ mode) ∧
      i = ⟨[(x, .int 256)], .base (.evm .sload [.var p])⟩ ∧ int256? P pty = some sg ∧
      valClass P b v = some (.word 256 sg) ∧ v < b.values.size ∧ x ∉ dU ∧ r.val v = some (.var x) ∧
      storageRoot P b r k = some p ∧ dN' = v :: dN ∧ dU' = x :: dU) ∨
    (∃ pty op p o k sg sg', st.kind = .store ⟨.root k, #[], pty⟩ op ∧
      i = ⟨[], .base (.evm .sstore [.var p, o])⟩ ∧ int256? P pty = some sg ∧
      valClass P b op.value = some (.word 256 sg') ∧ op.value ∈ dN ∧ r.val op.value = some o ∧
      storageRoot P b r k = some p ∧ dN' = dN ∧ dU' = dU) := by
  obtain ⟨id, kind⟩ := st
  cases kind with
  | «end» a => simp [stmtOk] at hok
  | checkIndex => simp [stmtOk] at hok
  | drop => simp [stmtOk] at hok
  | store place op =>
    obtain ⟨base, path, pty⟩ := place
    simp only [stmtOk, storeOk] at hok
    split at hok
    · next _ p o hi =>
      simp only [List.cons.injEq, and_true] at hi
      subst hi
      split at hok
      · next _ _ _ k sg wbits sg' hsg hcl =>
        split at hok
        · next hc =>
          obtain ⟨rfl, hpath, hin, hvi, hroot⟩ := hc
          cases hok
          simp only [Array.isEmpty_iff] at hpath
          subst hpath
          exact .inr ⟨pty, op, p, o, k, sg, sg', rfl, rfl, hsg, hcl, hin, valIs_eq hvi, hroot, rfl, rfl⟩
        · cases hok
      · cases hok
    · cases hok
  | define v e =>
    cases e
    all_goals simp only [stmtOk, List.isEmpty_cons, Bool.false_eq_true, ite_false] at hok
    all_goals try contradiction
    case load place mode =>
      obtain ⟨base, path, pty⟩ := place
      simp only [loadOk] at hok
      split at hok
      · next _ x bits p hi =>
        simp only [List.cons.injEq, and_true] at hi
        subst hi
        split at hok
        · next _ _ _ k sg wbits sg' hsg hcl =>
          split at hok
          · next hc =>
            obtain ⟨rfl, rfl, rfl, hpath, hv, hx, hvi, hroot⟩ := hc
            cases hok
            simp only [Array.isEmpty_iff] at hpath
            subst hpath
            exact .inl ⟨v, pty, mode, x, p, k, _, rfl, rfl, hsg, hcl, hv, hx, valIs_eq hvi, hroot, rfl, rfl⟩
          · cases hok
        · cases hok
      · cases hok

/-- The located root `k` of `Inv`'s frame, a whole slot of storage held by the U parameter value `vp`: its slot `a`,
    held there. -/
theorem Inv.storageRoot {W : W} {s : InterpState} {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {dN : List ValueId} {dU : List Nat} {k p : Nat} (hinv : Inv W s P b r fr env dN dU)
    (hroot : storageRoot P b r k = some p) :
    ∃ info a, b.roots[k]? = some info ∧ pinnedSpace P info.ty .storage = .storage ∧
      fr.roots[k]? = some (some (.host .storage a none)) ∧ env[p]? = some (.int 256 a) := by
  obtain ⟨info, hrk, hbk, hsp, hpin⟩ := storageRoot_some hroot
  obtain ⟨ref, href⟩ := hinv.located k info hbk
  obtain ⟨info', src, hi', hsrc, hrr⟩ := hinv.rel.2.2.2.2.2 k ref href
  rw [hinv.body, hbk] at hi'
  cases hi'
  rw [hrk] at hsrc
  cases hsrc
  simp only [RootRel, hsp] at hrr
  obtain ⟨a, rfl, ha⟩ := valRel_stateRef hrr
  exact ⟨info, a, hbk, hpin, href, ha⟩

/-- A statement carried by one U instruction (A1, A2) whose instruction goes on: the statement's spec steps, `Inv`
    and `StRel` kept. -/
theorem stmt1_step {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {W : W} {s : InterpState} {b : Body} {r : FnRec} {fr : Frame} {env env' : HEnv} {dN dN' : List ValueId}
    {dU dU' : List Nat} {blk : Block} {st : Statement} {i : HStmt} {rest : List Frame} {w : World}
    {c : Fe.Sonatina.H.Ctx} {structs : List (String × List Fe.Sonatina.Ty)} {hs hs' : Fe.Sonatina.H.State}
    {vals : List Fe.Sonatina.H.Val}
    (hok : stmtOk P b r dN dU st [i] = some (dN', dU')) (hinv : Inv W s P b r fr env dN dU)
    (hat : AtStmt fr blk st) (hrel : StRel W s w hs) (hi : stepInst c I env hs i.inst = .ok vals hs')
    (hb : bindVals structs env i.dsts vals = some env') :
    ∃ fr' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w' ∧
      fr'.block = fr.block ∧ fr'.stmt = fr.stmt + 1 ∧ Inv W s P b r fr' env' dN' dU' ∧ StRel W s w' hs' := by
  obtain ⟨id, kind⟩ := st
  rcases stmt1_cases hok with ⟨v, pty, mode, x, p, k, sg, hk, rfl, hsg, hcl, hv, hx, hvx, hroot, rfl, rfl⟩ |
    ⟨pty, op, p, o, k, sg, sg', hk, rfl, hsg, hcl, hin, hvo, hroot, rfl, rfl⟩
  · simp only at hk
    subst hk
    obtain ⟨info, a, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    obtain ⟨tinfo, ht, hint⟩ := int256?_some hsg
    rw [stepInst_sload ha] at hi
    cases hi
    have henv := bindVals_one hb
    subst henv
    have hacc : w.accounts = hs.world.accounts := hrel.1.1
    refine ⟨_, w, steps_loadRoot P I hat (hinv.body ▸ hbk) hfr hpin ht hint (hinv.envSize ▸ hv), rfl, rfl, ?_,
      hrel⟩
    refine Inv.setVal hinv (fun j hj => ?_) (fun _ h => List.mem_cons_of_mem _ h) hv hcl ?_ ?_
    · exact insert_ne (fun he => hx (he ▸ hj))
    · rw [hvx]
      simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self, hacc]
      exact ⟨rfl, (pattern_ofPattern sg sg (toNat_lt_pow _)).symm, by decide, Sem.IntTy.ofPattern_fits _ (by simp) _⟩
    · intro j hj
      rw [hvx] at hj
      cases hj
      exact List.mem_cons_self
  · simp only at hk
    subst hk
    obtain ⟨info, a, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    obtain ⟨tinfo, ht, hint⟩ := int256?_some hsg
    obtain ⟨xv, hxv⟩ := hinv.defined _ hin
    obtain ⟨c', hc', hr'⟩ := hinv.rel.2.2.2.2.1 _ _ hxv
    rw [hinv.body, hcl] at hc'
    cases hc'
    obtain ⟨n, rfl, hev⟩ := valRel_word256 hr'
    rw [hvo] at hev
    simp only [Option.bind_some] at hev
    rw [stepInst_sstore ha hev] at hi
    by_cases hperm : I.perm = true
    · simp only [hperm, ite_true, IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have henv := bindVals_nil hb
      subst henv
      refine ⟨_, _, (steps_storeRoot P I hat (hinv.body ▸ hbk) hfr hpin ht hint hxv).1 hperm, rfl, rfl,
        hinv.succ, ?_, hrel.2⟩
      obtain ⟨ha', hl, hrd, hfd, hc⟩ := hrel.1
      exact ⟨by simp [stored, ha', pattern_signed 256 sg sg'], hl, hrd, hfd, hc⟩
    · simp [hperm] at hi

/-- A statement carried by one U instruction (A1, A2) whose instruction exits: the spec exits so too. -/
theorem stmt1_exit {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {W : W} {s : InterpState} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {dN dN' : List ValueId}
    {dU dU' : List Nat} {blk : Block} {st : Statement} {i : HStmt} {rest : List Frame} {w : World}
    {c : Fe.Sonatina.H.Ctx} {hs : Fe.Sonatina.H.State} {e : Exit World}
    (hok : stmtOk P b r dN dU st [i] = some (dN', dU')) (hinv : Inv W s P b r fr env dN dU)
    (hat : AtStmt fr blk st) (hi : stepInst c I env hs i.inst = .exit e) :
    ∃ e', (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s' w' ∧
      StepExits P (specHost regionLen creations) I m s' w' e') ∧ ExitRel e e' := by
  obtain ⟨id, kind⟩ := st
  rcases stmt1_cases hok with ⟨v, pty, mode, x, p, k, sg, hk, rfl, hsg, hcl, hv, hx, hvx, hroot, rfl, rfl⟩ |
    ⟨pty, op, p, o, k, sg, sg', hk, rfl, hsg, hcl, hin, hvo, hroot, rfl, rfl⟩
  · obtain ⟨info, a, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    rw [stepInst_sload ha] at hi
    cases hi
  · simp only at hk
    subst hk
    obtain ⟨info, a, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    obtain ⟨tinfo, ht, hint⟩ := int256?_some hsg
    obtain ⟨xv, hxv⟩ := hinv.defined _ hin
    obtain ⟨c', hc', hr'⟩ := hinv.rel.2.2.2.2.1 _ _ hxv
    rw [hinv.body, hcl] at hc'
    cases hc'
    obtain ⟨n, rfl, hev⟩ := valRel_word256 hr'
    rw [hvo] at hev
    simp only [Option.bind_some] at hev
    rw [stepInst_sstore ha hev] at hi
    by_cases hperm : I.perm = true
    · simp [hperm] at hi
    · simp only [hperm, Bool.false_eq_true, ite_false, IRes.exit.injEq] at hi
      subst hi
      obtain ⟨m, hm, hx⟩ :=
        (steps_storeRoot P I (rest := rest) (s := s) (w := w) hat (hinv.body ▸ hbk) hfr hpin ht hint hxv).2
          (by simpa using hperm)
      exact ⟨.static, ⟨m, s, w, hm, hx⟩, .static⟩

/-- A statement carried by one U instruction (A1, A2): its instruction is never `ub`. -/
theorem stmt1_noUb {P : Program} {I : ExecutionEnv} {W : W} {s : InterpState} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {dN dN' : List ValueId} {dU dU' : List Nat} {st : Statement} {i : HStmt}
    {c : Fe.Sonatina.H.Ctx} {hs : Fe.Sonatina.H.State}
    (hok : stmtOk P b r dN dU st [i] = some (dN', dU')) (hinv : Inv W s P b r fr env dN dU) :
    stepInst c I env hs i.inst ≠ .ub := by
  rcases stmt1_cases hok with ⟨v, pty, mode, x, p, k, sg, hk, rfl, hsg, hcl, hv, hx, hvx, hroot, rfl, rfl⟩ |
    ⟨pty, op, p, o, k, sg, sg', hk, rfl, hsg, hcl, hin, hvo, hroot, rfl, rfl⟩
  · obtain ⟨info, a, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    rw [stepInst_sload ha]
    simp
  · obtain ⟨info, a, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    obtain ⟨xv, hxv⟩ := hinv.defined _ hin
    obtain ⟨c', hc', hr'⟩ := hinv.rel.2.2.2.2.1 _ _ hxv
    rw [hinv.body, hcl] at hc'
    cases hc'
    obtain ⟨n, rfl, hev⟩ := valRel_word256 hr'
    rw [hvo] at hev
    simp only [Option.bind_some] at hev
    rw [stepInst_sstore ha hev]
    split <;> simp

/-- A statement carried by one U instruction (A1, A2): an EVM operation, which the relation runs by `stepInst`. -/
theorem stmt1_inst {P : Program} {b : Body} {r : FnRec} {dN dN' : List ValueId} {dU dU' : List Nat}
    {st : Statement} {i : HStmt} (hok : stmtOk P b r dN dU st [i] = some (dN', dU')) :
    ∃ eop args, i.inst = .base (.evm eop args) := by
  rcases stmt1_cases hok with ⟨_, _, _, _, p, _, _, _, rfl, _⟩ | ⟨_, _, p, o, _, _, _, _, rfl, _⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-! ## Soundness of the terminator template -/

/-- A6: the U `return` whose N block is past its statements: the spec frame is at its `return`, of a value related to
    what U returns. -/
theorem term_sound {P : Program} {I : ExecutionEnv} {W : W} {s : InterpState} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {dN : List ValueId} {dU : List Nat} {blk : Block} {ht : HTerm} {hs : Fe.Sonatina.H.State}
    {vals : List Fe.Sonatina.H.Val}
    (htok : termOk P b r dN blk.terminator ht = true) (hinv : Inv W s P b r fr env dN dU)
    (hb : b.blocks[fr.block]? = some blk) (hend : blk.statements[fr.stmt]? = none)
    (h : stepTerm I env hs ht = .ret vals) :
    ∃ v, AtReturn fr v ∧ ValRel W s r.ret v vals.head? := by
  have hb' : fr.body.blocks[fr.block]? = some blk := hinv.body ▸ hb
  have hat := fun {ret : Option Operand} {v : Value} (ht' : blk.terminator = .return ret) (hv : RetVal fr ret v) =>
    atReturn_of (hinv.body ▸ hinv.flags) hb' hend ht' hinv.rel.1 hinv.rel.2.2.2.1 hinv.rel.2.2.1 hv
  unfold termOk at htok
  split at htok
  · next ops hterm =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at htok
    obtain ⟨hret, rfl⟩ := htok
    simp only [stepTerm, List.mapM_nil, Option.pure_def, TRes.ret.injEq] at h
    subst h
    refine ⟨unitValue, hat hterm rfl, ?_⟩
    rw [hret]; trivial
  · next op ops hterm =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htok
    obtain ⟨⟨hin, hcl⟩, hops⟩ := htok
    obtain ⟨x, hx⟩ := hinv.defined _ hin
    obtain ⟨c, hc, hr⟩ := hinv.rel.2.2.2.2.1 _ _ hx
    rw [hinv.body, hcl] at hc
    cases hc
    refine ⟨x, hat hterm hx, ?_⟩
    simp only [stepTerm] at h
    split at h
    · next vals' hm =>
      cases h
      cases hv : r.val op.value with
      | none =>
        rw [hv] at hops hr
        cases ops with
        | nil => simp at hm; subst hm; exact hr
        | cons => simp [opsIs] at hops
      | some a =>
        rw [hv] at hops hr
        cases ops with
        | nil => simp [opsIs] at hops
        | cons o os =>
          cases os with
          | nil =>
            simp only [opsIs] at hops
            have := opEq_eq hops
            subst this
            simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind] at hm
            cases he : evalOp env a with
            | none => simp [he] at hm
            | some y =>
              simp [he] at hm
              subst hm
              simpa [he] using hr
          | cons => simp [opsIs] at hops
    · cases h
  · cases htok

/-- A6: a U `return` neither jumps nor halts. -/
theorem term_ret_only {P : Program} {I : ExecutionEnv} {b : Body} {r : FnRec} {dN : List ValueId} {t : Terminator}
    {ht : HTerm} {env : HEnv} {hs : Fe.Sonatina.H.State} (htok : termOk P b r dN t ht = true) :
    (∀ d, stepTerm I env hs ht ≠ .goto d) ∧ (∀ o, stepTerm I env hs ht ≠ .halt o) := by
  unfold termOk at htok
  split at htok
  · next ops =>
    simp only [stepTerm]
    constructor <;> intro _ <;> split <;> simp
  · next op ops =>
    simp only [stepTerm]
    constructor <;> intro _ <;> split <;> simp
  · cases htok

end Fe.Link2
