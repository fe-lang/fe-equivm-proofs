import Fe.Sonatina.Link2.Inv

/-!
# The templates of slice S1 and their soundness (`s4/link2/POC-PLAN.md` §3.4 A1–A6, tip T2b)

Each template takes one N statement and the U instructions the plan says carry it (its range: none or one here), and
checks the pair against the plan's value and root maps (`tmplOk`, a function to `Option`, from the checker's state
`Abs` before it to the one after it):

- A1 `define v = load (root k) []`, an integer of 256 bits in a whole storage slot: `x = evm_sload vp`, `vp` the U
  parameter that holds the root's slot, `x` fresh and where the plan holds `v`;
- A2 `store (root k) [] ← src`, the same place: `evm_sstore vp ρ(src)`;
- A3 `define v = forward src`: no instruction, `v` held where `src` is;
- A4 `define v = const ()` (unit, an empty tuple or struct): no instruction, `v` held nowhere;
- A5 `define v = const c`, an integer or `bool` the compiler evaluated: no instruction, `v` held as an immediate;
- a fold, `define v = e` of any other expression: no instruction, `v` held as an immediate (or nowhere, erased) of the
  value the evaluator computes for `e` (`Fold.foldP`) from the values U holds as immediates (`known`);
- A6 `return` / `return v` against U's `return` / `return ρ(v)` (`termOk`);
- C10, a cast carried by nothing: `define v = scalarCast u dst`, or `bitcast(u)`, of an integer to an integer of the
  same width (`castTys`, `castOk`): `v` held where `u` is;
- C2's builtins that read the call: `define v = CallDataSize()` or `CallDataLoad(x)`, a `u256`, carried by
  `z = evm_calldatasize` or `z = evm_calldataload ρ(x)`, `z` fresh where the plan holds `v` (`envOk`).

The class of each value a template defines goes in the checker's state (`Abs.cls`, tip T4c4): its type's (`valClass`)
for A1, A4, A5 and folds, `src`'s for A3 (which must be `v`'s type's); a template reads an operand's class there.

A7, the entry, is `Link2/FuncSim.lean`'s (`enter`).

Soundness (`tmpl0_sound`, `tmpl1_sound`, `term_sound`): from a spec frame and an H environment related by `Inv`
(`Link2/Inv.lean`), the range's H run gives the statement's spec steps with `Inv` and `StRel` kept, or an exit the spec
makes too (`static`, for a store in a static call); never `ub` (`Sim`).  The checker's statement kinds are these, the
calls' (`Link2/Call.lean`) and the slot templates' (`Link2/Slots.lean`), one dispatcher over them (`stmtOk`,
`Link2/FuncCheck.lean`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HSection BOut stepInst stepTerm bindVals evalOp IRes TRes)

/-! ## The checks -/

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
    match info.kind with
    | .provider _ =>
      if info.space = .storage ∧ pinnedSpace P info.ty .storage = .storage then some p else none
    | _ => none
  | _, _ => none

theorem storageRoot_some {P : Program} {b : Body} {r : FnRec} {k : RootId} {p : Nat}
    (h : storageRoot P b r k = some p) :
    ∃ info, r.root k = some (.param p) ∧ b.roots[k]? = some info ∧ (∃ bd, info.kind = .provider bd) ∧
      info.space = .storage ∧ pinnedSpace P info.ty .storage = .storage := by
  unfold storageRoot at h
  split at h
  · next p' info hr hi =>
    split at h
    · next bd hk =>
      split at h
      · next hc => cases h; exact ⟨info, hr, hi, ⟨bd, hk⟩, hc.1, hc.2⟩
      · cases h
    · cases h
  · cases h

/-- A1: `define v = load (root k) []` of a 256-bit integer in storage, carried by `x = evm_sload vp`. -/
def loadOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) : List HStmt → Option Abs
  | [⟨[(x, .int bits)], .base (.evm .sload [.var p])⟩] =>
    match place.base, int256? P place.ty, valClass P b v with
    | .root k, some sg, some (.word wbits sg') =>
      if bits = 256 ∧ wbits = 256 ∧ sg' = sg ∧ place.path.isEmpty = true ∧ v < b.values.size ∧ x ∉ a.dU ∧
          valIs r v (some (.var x)) = true ∧ storageRoot P b r k = some p then
        some { a with dN := (v, .word wbits sg') :: a.dN, dU := x :: a.dU }
      else none
    | _, _, _ => none
  | _ => none

/-- A2: `store (root k) [] ← src` of a 256-bit integer in storage, carried by `evm_sstore vp ρ(src)`. -/
def storeOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (place : IR.Place) (op : Operand) : List HStmt → Option Abs
  | [⟨[], .base (.evm .sstore [.var p, o])⟩] =>
    match place.base, int256? P place.ty, a.cls op.value with
    | .root k, some _, some (.word wbits _) =>
      if wbits = 256 ∧ place.path.isEmpty = true ∧ valIs r op.value (some o) = true ∧
          storageRoot P b r k = some p then
        some a
      else none
    | _, _, _ => none
  | _ => none

/-- A3: `define v = forward src`, carried by nothing: `v` held where `src` is, of `src`'s class (`v`'s type's). -/
def forwardOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (op : Operand) : Option Abs :=
  match a.cls op.value with
  | some c =>
    if v < b.values.size ∧ valClass P b v = some c ∧ valEq r v op.value = true then some { a with dN := (v, c) :: a.dN }
    else none
  | none => none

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

/-- A4, A5: `define v = const c` of a constant the compiler evaluated, carried by nothing, of `v`'s type's class. -/
def constOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (c : SConst) : Option Abs :=
  match constOf? c, valClass P b v with
  | some cv, some cl =>
    if v < b.values.size ∧ constRel P b r v cv = true then some { a with dN := (v, cl) :: a.dN } else none
  | _, _ => none

/-- The value of the defined N value `u` of a word class (`dN`'s) that U holds as an immediate: the spec value of that
    class with that bit pattern (`wordValue`). -/
def known (r : FnRec) (dN : List (ValueId × Class)) (u : ValueId) : Option Value :=
  match dN.lookup u, r.val u with
  | some (.word bits sg), some (.imm _ x) => if 0 < bits then some (wordValue bits sg x) else none
  | _, _ => none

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
def foldOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (e : Expr) : Option Abs :=
  match valClass P b v, Fold.foldP P b (known r a.dN) e with
  | some c, some x =>
    if v < b.values.size ∧ heldAs r v c x = true then some { a with dN := (v, c) :: a.dN } else none
  | _, _ => none

/-- The type a builtin reads the word of, for a parameter of type `ty` passed an integer (`scalarArgs`): the target of
    the capability `ty`, or `ty`; a scalar type. -/
def wordTy? (P : Program) (ty : TypeId) : Option TypeId :=
  ((P.types[ty]?).map fun info => match info.kind with
    | .capability _ target => target
    | _ => ty).filter (scalarTy? P)

/-- C10: the classes of a cast the spec computes (`castP`) from `src` to `dst`: an integer type (of more than one bit)
    or `bool`, of no one-field product, to an integer type of more than one bit. -/
def castTys (P : Program) (src dst : TypeId) : Option (Class × Class) :=
  match P.types[src]?, intTy? P dst with
  | some si, some ⟨bits', sg'⟩ =>
    if (oneField si).isSome || bits' ≤ 1 then none
    else match si.kind with
      | .int bits sg => if bits ≤ 1 then none else some (.word bits sg, .word bits' sg')
      | .bool => some (.word 1 false, .word bits' sg')
      | _ => none
  | _, _ => none

/-- C10: U's cast `cop` of a value of `bits` bits, signed if `sg`, to `bits'` bits gives the target's pattern of the
    integer: `zext` of an unsigned one (a `bool` is), `sext` of a signed one, `trunc` to no more bits. -/
def castIs : Fe.Sonatina.CastOp → Bool → Nat → Nat → Bool
  | .zext, sg, _, _ => !sg
  | .sext, sg, _, _ => sg
  | .trunc, _, bits, bits' => decide (bits' ≤ bits)
  | _, _, _, _ => false

/-- C10: `define v = cast u` from `src` to `dst` (`castTys`; `scalarCast u dst` with `src` the type of `u`, or a
    `bitcast` intrinsic with `src` the word of its parameter and `dst` its result), `u` of the source class:
    - carried by nothing (`tmplOk`, before the fold): the same width, an integer source, `v` held as `u` is;
    - carried by `z = cop ρ(u) i{bits'}` (`opOk`, `castIs`), `z` fresh where the plan holds `v`. -/
def castOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v u : ValueId) (src dst : TypeId) :
    List HStmt → Option Abs
  | seg =>
    match castTys P src dst with
    | some (.word bits sg, .word bits' sg') =>
      if a.cls u = some (.word bits sg) ∧ v < b.values.size ∧ valClass P b v = some (.word bits' sg') then
        match seg with
        | [] =>
          if bits ≠ 1 ∧ bits' = bits ∧ valEq r v u = true then some { a with dN := (v, .word bits' sg') :: a.dN }
          else none
        | [⟨[(z, _)], .base (.cast cop ou (.int bits''))⟩] =>
          if bits'' = bits' ∧ castIs cop sg bits bits' = true ∧ valIs r u (some ou) = true ∧ z ∉ a.dU ∧
              valIs r v (some (.var z)) = true then
            some { a with dN := (v, .word bits' sg') :: a.dN, dU := z :: a.dU }
          else none
        | _ => none
      else none
    | _ => none

/-- C10's `bitcast` intrinsic: `define v = call g(u)`, no effect argument, `g` the intrinsic `bitcast` of one parameter
    `p` of a word type (`wordTy?`) and of result `res`: `castOk` from the word of `p` to `res`. -/
def bitcastOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (g : FuncId) (args : Array Operand)
    (effs : Array EffectArg) (seg : List HStmt) : Option Abs :=
  if effs.isEmpty then
    match (P.funcs[g]?).map (·.kind), args.toList with
    | some (FuncKind.intrinsic .bitcast ps res _), [u] =>
      match ps.toList with
      | [p] => (wordTy? P p).bind fun t => castOk P b r a v u.value t res seg
      | _ => none
    | _, _ => none
  else none

/-- Builtins that read the EVM context with no argument (`host.ctx`), paired with their EVM op. -/
def ctxBuiltin? (name : Builtin) (eop : Fe.Sonatina.EvmOp) : Option Fe.Host.Ctx :=
  match name with
  | .Address => match eop with | .address => some .address | _ => none
  | .Caller => match eop with | .caller => some .caller | _ => none
  | .CallValue => match eop with | .callValue => some .callValue | _ => none
  | .Origin => match eop with | .origin => some .origin | _ => none
  | .GasPrice => match eop with | .gasPrice => some .gasPrice | _ => none
  | .CoinBase => match eop with | .coinbase => some .coinBase | _ => none
  | .Timestamp => match eop with | .timestamp => some .timestamp | _ => none
  | .Number => match eop with | .number => some .number | _ => none
  | .PrevRandao => match eop with | .prevRandao => some .prevRandao | _ => none
  | .GasLimit => match eop with | .gasLimit => some .gasLimit | _ => none
  | .ChainId => match eop with | .chainId => some .chainId | _ => none
  | .BaseFee => match eop with | .baseFee => some .baseFee | _ => none
  | .BlobBaseFee => match eop with | .blobBaseFee => some .blobBaseFee | _ => none
  | .SelfBalance => match eop with | .selfBalance => some .selfBalance | _ => none
  | .Gas => match eop with | .gas => some .gas | _ => none
  | .CallDataSize => match eop with | .calldataSize => some .callDataSize | _ => none
  | .CodeSize => match eop with | .codeSize => some .codeSize | _ => none
  | .ReturnDataSize => match eop with | .returnDataSize => some .returnDataSize | _ => none
  | _ => none

/-- Builtins that take one 256-bit word argument and read a 256-bit EVM word, paired with their EVM op. -/
def word1Builtin? (name : Builtin) (eop : Fe.Sonatina.EvmOp) : Bool :=
  match name with
  | .CallDataLoad => match eop with | .calldataLoad => true | _ => false
  | .Sload => match eop with | .sload => true | _ => false
  | .Balance => match eop with | .balance => true | _ => false
  | .BlockHash => match eop with | .blockHash => true | _ => false
  | .BlobHash => match eop with | .blobHash => true | _ => false
  | .ExtCodeSize => match eop with | .extCodeSize => true | _ => false
  | .ExtCodeHash => match eop with | .extCodeHash => true | _ => false
  | _ => false

/-- Builtins that take three 256-bit word arguments (`addmod`, `mulmod`), paired with their EVM op. -/
def word3Builtin? (name : Builtin) (eop : Fe.Sonatina.EvmOp) : Bool :=
  match name with
  | .AddMod => match eop with | .addMod => true | _ => false
  | .MulMod => match eop with | .mulMod => true | _ => false
  | _ => false

/-- A 256-bit word operand check for EVM builtins: parameter of a word type (`wordTy?`), argument of class
    `word 256`, held as `o`. -/
def evmWordArgOk (P : Program) (r : FnRec) (a : Abs) (p : TypeId) (x : Operand) (o : Fe.Sonatina.Operand) : Bool :=
  (wordTy? P p).isSome && (match a.cls x.value with
    | some (.word 256 _) => true
    | _ => false) && valIs r x.value (some o)

/-- One-instruction EVM builtins: 0-arg context readers (`ctxBuiltin?`), 1-arg readers (`word1Builtin?`),
    3-arg modular arithmetic (`word3Builtin?`), and `Sstore` (`dsts = []`, `v` erased). -/
def envOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (g : FuncId) (args : Array Operand)
    (effs : Array EffectArg) : List HStmt → Option Abs
  | [⟨[(z, _)], .base (.evm eop ops)⟩] =>
    match (P.funcs[g]?).map (·.kind) with
    | some (FuncKind.intrinsic (.builtin name) ps res _) =>
      if effs.isEmpty = true ∧
          (match ps.toList, args.toList, ops with
            | [], [], [] => (ctxBuiltin? name eop).isSome
            | [p], [x], [o] => word1Builtin? name eop && evmWordArgOk P r a p x o
            | [p0, p1, p2], [x0, x1, x2], [o0, o1, o2] =>
              word3Builtin? name eop && evmWordArgOk P r a p0 x0 o0 &&
                evmWordArgOk P r a p1 x1 o1 && evmWordArgOk P r a p2 x2 o2
            | _, _, _ => false) = true ∧
          intTy? P res = some ⟨256, false⟩ ∧ v < b.values.size ∧ valClass P b v = some (.word 256 false) ∧
          z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
        some { a with dN := (v, .word 256 false) :: a.dN, dU := z :: a.dU }
      else none
    | _ => none
  | [⟨[], .base (.evm .sstore [o0, o1])⟩] =>
    match (P.funcs[g]?).map (·.kind) with
    | some (FuncKind.intrinsic (.builtin .Sstore) ps _ _) =>
      match ps.toList, args.toList with
      | [p0, p1], [x0, x1] =>
        if effs.isEmpty = true ∧ evmWordArgOk P r a p0 x0 o0 = true ∧
            evmWordArgOk P r a p1 x1 o1 = true ∧ v < b.values.size ∧
            valClass P b v = some .erased ∧ valIs r v none = true then
          some { a with dN := (v, .erased) :: a.dN }
        else none
      | _, _ => none
    | _ => none
  | _ => none

/-- `checkIndex index array` carried by no U instruction (constant-folded in U): the array has `len` elements and
    `index` is a known unsigned constant `< len`. -/
def checkIndex0Ok (P : Program) (r : FnRec) (a : Abs) (index : Index) (array : TypeId) : Option Abs :=
  match P.types[array]? with
  | some tinfo =>
    match tinfo.kind with
    | .array _ len =>
    let ok := match index with
      | .const k => decide (k < len)
      | .value idx =>
        match a.cls idx, r.val idx with
        | some (.word bits false), some (.imm bits' k) =>
          decide (1 < bits ∧ bits' = bits ∧ k < 2 ^ bits ∧ k < len)
        | _, _ => false
      if ok then some a else none
    | _ => none
  | none => none

/-- A1–A5, C2's builtins that read the call, C10's casts carried by nothing, and folds: the statement `st` against the
    U instructions `seg` that carry it, from the checker's state `a` before it: the state after it, if a template
    accepts the pair. -/
def tmplOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (st : Statement) (seg : List HStmt) : Option Abs :=
  match st.kind with
  | .define v (.load place _) => loadOk P b r a v place seg
  | .store place op => storeOk P b r a place op seg
  | .define v (.forward op) => if seg.isEmpty then forwardOk P b r a v op else none
  | .define v (.const c) => if seg.isEmpty then constOk P b r a v c else none
  | .define v (.scalarCast u dst) =>
    if seg.isEmpty then
      match (b.values[u.value]?).bind fun info => castOk P b r a v u.value info.ty dst [] with
      | some a' => some a'
      | none => foldOk P b r a v (.scalarCast u dst)
    else none
  | .define v (.call sp g args effs) =>
    if seg.isEmpty then
      match bitcastOk P b r a v g args effs [] with
      | some a' => some a'
      | none => foldOk P b r a v (.call sp g args effs)
    else envOk P b r a v g args effs seg
  | .define v e => if seg.isEmpty then foldOk P b r a v e else none
  | .checkIndex index array => if seg.isEmpty then checkIndex0Ok P r a index array else none
  | _ => none

/-- U's return operands are where U holds the returned value. -/
def opsIs : Option Fe.Sonatina.Operand → List Fe.Sonatina.Operand → Bool
  | none, [] => true
  | some a, [o] => opEq a o
  | _, _ => false

/-- A6: the N block's `return` against the U block's terminator. -/
def termOk (r : FnRec) (dN : List (ValueId × Class)) : Terminator → HTerm → Bool
  | .return none, .base (.ret ops) => r.ret == .erased && ops.isEmpty
  | .return (some op), .base (.ret ops) =>
    dN.lookup op.value == some r.ret && opsIs (r.val op.value) ops
  | _, _ => false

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
theorem known_sound {W : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} (hinv : Inv W s base P b r fr env a) {u : ValueId} {y : Value}
    (h : known r a.dN u = some y) : fr.env[u]? = some (some y) := by
  unfold known at h
  split at h
  · next bits sg _ x hcl hval =>
    split at h
    · next hb =>
      cases h
      obtain ⟨y', hy', hrel⟩ := hinv.vals u _ hcl
      rw [hval] at hrel
      obtain ⟨-, rfl⟩ := valRel_word_eq hb hrel
      exact hy'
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
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {id v : Nat} {e : Expr}
    {rest : List Frame} {w : World}
    (hok : foldOk P b r a v e = some a') (hinv : Inv W s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v e⟩) :
    ∃ fr', Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧ fr'.block = fr.block ∧ fr'.stmt = fr.stmt + 1 ∧
      Inv W s base P b r fr' env a' := by
  unfold foldOk at hok
  split at hok
  · next c x hc hx =>
    split at hok
    · next hcond =>
      obtain ⟨hv, hheld⟩ := hcond
      cases hok
      refine ⟨_, Fold.foldP_steps hat hinv.frOk hinv.body (fun u y h => known_sound hinv h) hx (hinv.envSize ▸ hv), rfl,
        rfl, ?_⟩
      obtain ⟨hrel, hnv⟩ := heldAs_rel (W := W) (s := s) (env := env) hheld
      exact Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv hrel (fun k hk => absurd hk (hnv k))
    · cases hok
  · cases hok

/-! ## Words of intrinsic parameters -/

theorem wordTy?_spec {P : Program} {ty t : TypeId} {n : Int} (h : wordTy? P ty = some t) :
    scalarTy? P t = true ∧ Fold.scalarArgsP P #[ty] #[.int n] = some (#[t], #[.int n]) := by
  simp only [wordTy?, Option.filter_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨info, hi, rfl⟩, hs⟩ := h
  refine ⟨hs, ?_⟩
  have hz : (#[ty].zip #[Value.int n]) = #[(ty, .int n)] := by simp
  simp only [Fold.scalarArgsP, hz]
  rw [Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, hi]
  split <;> rename_i heq <;> simp_all

theorem wordTy?_spec2 {P : Program} {p q t t' : TypeId} {n m : Int} (h : wordTy? P p = some t)
    (h' : wordTy? P q = some t') :
    Fold.scalarArgsP P #[p, q] #[.int n, .int m] = some (#[t, t'], #[.int n, .int m]) := by
  simp only [wordTy?, Option.filter_eq_some_iff, Option.map_eq_some_iff] at h h'
  obtain ⟨⟨info, hi, rfl⟩, -⟩ := h
  obtain ⟨⟨info', hi', rfl⟩, -⟩ := h'
  have hz : (#[p, q].zip #[Value.int n, .int m]) = #[(p, .int n), (q, .int m)] := by simp
  simp only [Fold.scalarArgsP, hz]
  rw [Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, hi, hi']
  split <;> rename_i heq <;> split <;> rename_i heq' <;> simp_all

/-- As `wordTy?_spec`, for an argument that is no reference. -/
theorem wordTy?_arg {P : Program} {p t : TypeId} {x : Value} (h : wordTy? P p = some t) (hx : ∀ ref, x ≠ .ref ref) :
    Fold.scalarArgsP P #[p] #[x] = some (#[t], #[x]) := by
  simp only [wordTy?, Option.filter_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨info, hi, rfl⟩, -⟩ := h
  have hz : (#[p].zip #[x]) = #[(p, x)] := by simp
  simp only [Fold.scalarArgsP, hz]
  rw [Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, hi]
  split <;> rename_i heq <;> simp_all

theorem wordTy?_spec2_vals {P : Program} {p q t t' : TypeId} {x y : Value}
    (h : wordTy? P p = some t) (h' : wordTy? P q = some t')
    (hx : ∀ ref, x ≠ .ref ref) (hy : ∀ ref, y ≠ .ref ref) :
    Fold.scalarArgsP P #[p, q] #[x, y] = some (#[t, t'], #[x, y]) := by
  simp only [wordTy?, Option.filter_eq_some_iff, Option.map_eq_some_iff] at h h'
  obtain ⟨⟨info, hi, rfl⟩, -⟩ := h
  obtain ⟨⟨info', hi', rfl⟩, -⟩ := h'
  have hz : (#[p, q].zip #[x, y]) = #[(p, x), (q, y)] := by simp
  simp only [Fold.scalarArgsP, hz]
  rw [Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, hi, hi']
  split <;> rename_i heq <;> split <;> rename_i heq' <;> simp_all

theorem wordTy?_spec3 {P : Program} {p0 p1 p2 t0 t1 t2 : TypeId} {n0 n1 n2 : Int}
    (h0 : wordTy? P p0 = some t0) (h1 : wordTy? P p1 = some t1) (h2 : wordTy? P p2 = some t2) :
    scalarTy? P t0 = true ∧ scalarTy? P t1 = true ∧ scalarTy? P t2 = true ∧
      Fold.scalarArgsP P #[p0, p1, p2] #[.int n0, .int n1, .int n2] = some (#[t0, t1, t2], #[.int n0, .int n1, .int n2]) := by
  simp only [wordTy?, Option.filter_eq_some_iff, Option.map_eq_some_iff] at h0 h1 h2
  obtain ⟨⟨info0, hi0, rfl⟩, hs0⟩ := h0
  obtain ⟨⟨info1, hi1, rfl⟩, hs1⟩ := h1
  obtain ⟨⟨info2, hi2, rfl⟩, hs2⟩ := h2
  refine ⟨hs0, hs1, hs2, ?_⟩
  have hz : (#[p0, p1, p2].zip #[Value.int n0, .int n1, .int n2]) = #[(p0, .int n0), (p1, .int n1), (p2, .int n2)] := by simp
  simp only [Fold.scalarArgsP, hz]
  rw [Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, hi0, hi1, hi2]
  split <;> rename_i hq0 <;> split <;> rename_i hq1 <;> split <;> rename_i hq2 <;> simp_all

/-! ## Integer patterns -/

theorem wrap_pattern (bits : Nat) (sg : Bool) (n : Int) :
    Fe.Sonatina.wrap bits n = (Sem.IntTy.mk bits sg).pattern n := by
  simp [Fe.Sonatina.wrap, Sem.IntTy.pattern]

/-- The pattern of the value of a pattern is the pattern. -/
theorem pattern_ofPattern' (t : Sem.IntTy) {p : Nat} (hp : p < 2 ^ t.bits) : t.pattern (t.ofPattern p) = p := by
  obtain ⟨bits, sg⟩ := t
  simp only [Sem.IntTy.pattern, Sem.IntTy.ofPattern, Nat.mod_eq_of_lt hp] at hp ⊢
  have hM : (0 : Int) < ((2 ^ bits : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos _
  split
  · rw [Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hp)]
    simp
  · rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hp)]
    simp

/-- The value of a pattern fits the type. -/
theorem fits_ofPattern (t : Sem.IntTy) (hb : 0 < t.bits) {p : Nat} (hp : p < 2 ^ t.bits) :
    t.fits (t.ofPattern p) = true := by
  obtain ⟨bits, sg⟩ := t
  have h2 : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
    rw [← Nat.pow_succ']; congr 1; simp at hb; omega
  have hpI : (p : Int) < 2 ^ bits := by exact_mod_cast hp
  have h2I : (2 : Int) ^ bits = 2 * 2 ^ (bits - 1) := by exact_mod_cast h2
  have hc : ((2 ^ (bits - 1) : Nat) : Int) = (2 : Int) ^ (bits - 1) := by push_cast; rfl
  simp only [Sem.IntTy.fits, Sem.IntTy.ofPattern, Sem.IntTy.min, Sem.IntTy.max, Nat.mod_eq_of_lt hp, decide_eq_true_eq]
  cases sg
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    omega
  · simp only [Bool.true_and, ite_true, ge_iff_le]
    split
    · next h =>
      have := (Nat.cast_le (α := Int)).mpr (of_decide_eq_true h); omega
    · next h =>
      have := (Nat.cast_lt (α := Int)).mpr (Nat.lt_of_not_le fun h' => h (decide_eq_true h')); omega

theorem pattern_wrap (t : Sem.IntTy) (n : Int) : t.pattern (t.wrap n) = t.pattern n :=
  pattern_ofPattern' t (Sem.IntTy.pattern_lt t n)

theorem fits_wrap (t : Sem.IntTy) (hb : 0 < t.bits) (n : Int) : t.fits (t.wrap n) = true :=
  fits_ofPattern t hb (Sem.IntTy.pattern_lt t n)

theorem pattern_cast (t : Sem.IntTy) (a : Int) : ((t.pattern a : Nat) : Int) = a % 2 ^ t.bits := by
  have h : (0 : Int) ≤ a % ((2 ^ t.bits : Nat) : Int) :=
    Int.emod_nonneg _ (by have := Nat.two_pow_pos t.bits; omega)
  unfold Sem.IntTy.pattern
  rw [Int.toNat_of_nonneg h]
  push_cast
  rfl

theorem wrap_congr {bits : Nat} {x y : Int} (h : x % 2 ^ bits = y % 2 ^ bits) :
    Fe.Sonatina.wrap bits x = Fe.Sonatina.wrap bits y := by
  unfold Fe.Sonatina.wrap
  rw [h]

/-- An integer of a type of at least one bit is the value of its pattern: signed or unsigned, as the type is. -/
theorem int_of_pattern {bits : Nat} {sg : Bool} {n : Int} (hb : 0 < bits) (hn : (Sem.IntTy.mk bits sg).fits n = true) :
    (if sg then Fe.Sonatina.signed bits ((Sem.IntTy.mk bits sg).pattern n)
      else ((Sem.IntTy.mk bits sg).pattern n : Int)) = n := by
  have h := Sem.IntTy.ofPattern_pattern _ hb n hn
  have hlt := Sem.IntTy.pattern_lt ⟨bits, sg⟩ n
  generalize (Sem.IntTy.mk bits sg).pattern n = p at h hlt ⊢
  simp only [Sem.IntTy.ofPattern] at h
  dsimp only at h hlt
  rw [Nat.mod_eq_of_lt hlt] at h
  cases sg
  · simpa using h
  · simp only [Bool.true_and, ge_iff_le, ite_true] at h ⊢
    unfold Fe.Sonatina.signed
    split
    · next hp =>
      have hc : ¬ 2 ^ (bits - 1) ≤ p := by omega
      simpa [hc] using h
    · next hp =>
      have hc : 2 ^ (bits - 1) ≤ p := by omega
      simp only [hc] at h
      rw [← h]
      push_cast
      rfl

/-- A value of a word class and what U holds for it: an integer's pattern (of more than one bit), or a `bool`'s `0` or
    `1` at `i1`. -/
theorem valRel_word_cases {W : W} {s : InterpState} {bits : Nat} {sg : Bool} {x : Value}
    {h : Option Fe.Sonatina.H.Val} (hr : ValRel W s (.word bits sg) x h) :
    (∃ n, x = .int n ∧ h = some (.int bits ((Sem.IntTy.mk bits sg).pattern n)) ∧ bits ≠ 1 ∧
      (Sem.IntTy.mk bits sg).fits n = true) ∨
    (∃ c, x = .bool c ∧ h = some (.int 1 (if c then 1 else 0)) ∧ bits = 1) := by
  cases x <;> cases h <;> try simp [ValRel] at hr
  all_goals rename_i hv; cases hv <;> simp [ValRel] at hr
  · obtain ⟨rfl, rfl, h1, hf⟩ := hr
    exact .inl ⟨_, rfl, rfl, h1, hf⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    exact .inr ⟨_, rfl, rfl, rfl⟩

/-! ## C10: casts -/

/-- What `castTys` gives, as propositions. -/
theorem castTys_cases {P : Program} {src dst : TypeId} {c c' : Class} (h : castTys P src dst = some (c, c')) :
    ∃ si di bits' sg', P.types[src]? = some si ∧ oneField si = none ∧ P.types[dst]? = some di ∧
      di.kind = .int bits' sg' ∧ 1 < bits' ∧ c' = .word bits' sg' ∧
      ((∃ bits sg, si.kind = .int bits sg ∧ 1 < bits ∧ c = .word bits sg) ∨ (si.kind = .bool ∧ c = .word 1 false)) := by
  unfold castTys at h
  split at h
  · next si bits' sg' hs hd =>
    obtain ⟨di, b2, s2, hd', hk, hi⟩ := intTy?_isSome (by rw [hd]; rfl)
    rw [hd] at hi
    cases hi
    split at h
    · cases h
    · next hc =>
      simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, ne_eq, decide_eq_true_eq, not_or, not_not,
        not_le] at hc
      split at h
      · next bits sg hk' =>
        split at h
        · cases h
        · next hb =>
          cases h
          exact ⟨si, di, _, _, hs, hc.1, hd', hk, hc.2, rfl, .inl ⟨bits, sg, hk', by omega, rfl⟩⟩
      · next hk' =>
        cases h
        exact ⟨si, di, _, _, hs, hc.1, hd', hk, hc.2, rfl, .inr ⟨hk', rfl⟩⟩
      · cases h
  · cases h

/-- C10 on values: a value of the source class (`castTys`) casts (`castP`) to the target's value of the pattern U's
    cast computes: `zext` of an unsigned integer or a `bool`, `sext` of a signed one, `trunc` to no more bits. -/
theorem cast_rel {W : W} {s : InterpState} {P : Program} {src dst : TypeId} {bits bits' : Nat} {sg sg' : Bool}
    {cop : Fe.Sonatina.CastOp} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (ht : castTys P src dst = some (.word bits sg, .word bits' sg')) (hc : castIs cop sg bits bits' = true)
    (hr : ValRel W s (.word bits sg) x h) :
    ∃ p y, h = some (.int bits p) ∧ Fold.castP P src dst x = some y ∧
      ValRel W s (.word bits' sg') y (some (.int bits' (cop.eval bits p bits'))) := by
  obtain ⟨si, di, b', s', hs, ho, hd, hdk, hb', hc', hsrc⟩ := castTys_cases ht
  cases hc'
  rcases valRel_word_cases hr with ⟨n, rfl, rfl, hb1, hf⟩ | ⟨c, rfl, rfl, rfl⟩
  · rcases hsrc with ⟨bits0, sg0, hk, hlt, hcw⟩ | ⟨-, hcw⟩
    · cases hcw
      refine ⟨_, .int ((Sem.IntTy.mk bits' sg').wrap n), rfl, by simp [Fold.castP, Fold.castWrapP, hs, ho, hd, hdk, hk], ?_⟩
      have hev : cop.eval bits ((Sem.IntTy.mk bits sg).pattern n) bits' = Fe.Sonatina.wrap bits' n := by
        have hn := int_of_pattern (by omega : 0 < bits) hf
        cases cop <;> simp only [castIs, Bool.false_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        · subst hc
          simp only [Bool.false_eq_true, ite_false] at hn
          simp only [Fe.Sonatina.CastOp.eval, hn]
        · subst hc
          simp only [ite_true] at hn
          simp only [Fe.Sonatina.CastOp.eval, hn]
        · simp only [Fe.Sonatina.CastOp.eval]
          apply wrap_congr
          rw [pattern_cast]
          exact Int.emod_emod_of_dvd n (pow_dvd_pow 2 hc)
      rw [hev, wrap_pattern bits' sg']
      exact ⟨rfl, (pattern_wrap _ n).symm, by omega, fits_wrap _ (by simp; omega) n⟩
    · cases hcw
      exact absurd rfl hb1
  · rcases hsrc with ⟨bits0, sg0, -, hlt, hcw⟩ | ⟨hk, hcw⟩
    · cases hcw
      omega
    · cases hcw
      cases cop <;> simp only [castIs, Bool.false_eq_true, Bool.not_false, decide_eq_true_eq] at hc
      · have hk1 : (if c then 1 else 0 : Int) % 2 ^ bits' = (if c then 1 else 0 : Int) := by
          have : (2 : Int) ≤ 2 ^ bits' := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ bits')
            exact_mod_cast (by simpa using this : 2 ≤ 2 ^ bits')
          split <;> exact Int.emod_eq_of_lt (by omega) (by omega)
        refine ⟨_, .int (if c then 1 else 0), rfl, by simp [Fold.castP, Fold.castWrapP, hs, ho, hd, hdk, hk], ?_⟩
        have h2 : (2 : Int) ≤ 2 ^ (bits' - 1) := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ bits' - 1)
          exact_mod_cast (by simpa using this : 2 ≤ 2 ^ (bits' - 1))
        have h3 : (2 : Int) ^ bits' = 2 * 2 ^ (bits' - 1) := by
          rw [← pow_succ']; congr 1; omega
        refine ⟨rfl, ?_, by omega, ?_⟩
        · simp only [Fe.Sonatina.CastOp.eval, Fe.Sonatina.wrap, Sem.IntTy.pattern]
          congr 1
          split <;> simp
        · simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, decide_eq_true_eq]
          cases sg' <;> cases c <;> simp <;> omega
      · omega

/-- C10 carried by nothing: a value of the source class casts (`castP`) to a value U holds as it holds the source, the
    same width. -/
theorem cast0_rel {W : W} {s : InterpState} {P : Program} {src dst : TypeId} {bits : Nat} {sg sg' : Bool} {x : Value}
    {h : Option Fe.Sonatina.H.Val} (ht : castTys P src dst = some (.word bits sg, .word bits sg')) (hb : bits ≠ 1)
    (hr : ValRel W s (.word bits sg) x h) : ∃ y, Fold.castP P src dst x = some y ∧ ValRel W s (.word bits sg') y h := by
  obtain ⟨si, di, b', s', hs, ho, hd, hdk, hb', hc', hsrc⟩ := castTys_cases ht
  cases hc'
  rcases valRel_word_cases hr with ⟨n, rfl, rfl, hb1, hf⟩ | ⟨c, rfl, rfl, rfl⟩
  · rcases hsrc with ⟨bits0, sg0, hk, hlt, hcw⟩ | ⟨-, hcw⟩
    · cases hcw
      refine ⟨.int ((Sem.IntTy.mk bits sg').wrap n), by simp [Fold.castP, Fold.castWrapP, hs, ho, hd, hdk, hk], rfl, ?_, hb1,
        fits_wrap _ (by simp; omega) n⟩
      rw [pattern_wrap]
      rfl
    · cases hcw
      exact absurd rfl hb1
  · exact absurd rfl hb

/-- What `castOk` accepts carried by nothing, as propositions. -/
theorem castOk_nil {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v u : ValueId} {src dst : TypeId}
    (hok : castOk P b r a v u src dst [] = some a') :
    ∃ bits sg sg', castTys P src dst = some (.word bits sg, .word bits sg') ∧ bits ≠ 1 ∧
      a.cls u = some (.word bits sg) ∧ v < b.values.size ∧ r.val v = r.val u ∧
      a' = { a with dN := (v, .word bits sg') :: a.dN } := by
  unfold castOk at hok
  split at hok
  · next bits sg bits' sg' ht =>
    split at hok
    · next hc =>
      obtain ⟨hu, hv, -⟩ := hc
      simp only at hok
      split at hok
      · next hc' =>
        obtain ⟨hb, rfl, hvu⟩ := hc'
        cases hok
        exact ⟨_, sg, sg', ht, hb, hu, hv, valEq_eq hvu, rfl⟩
      · cases hok
    · cases hok
  · cases hok

/-- What `castOk` accepts carried by one instruction, as propositions. -/
theorem castOk_one {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v u : ValueId} {src dst : TypeId} {i : HStmt}
    (hok : castOk P b r a v u src dst [i] = some a') :
    ∃ z zt cop ou bits sg bits' sg', i = ⟨[(z, zt)], .base (.cast cop ou (.int bits'))⟩ ∧
      castTys P src dst = some (.word bits sg, .word bits' sg') ∧ a.cls u = some (.word bits sg) ∧
      v < b.values.size ∧ castIs cop sg bits bits' = true ∧ r.val u = some ou ∧ z ∉ a.dU ∧ r.val v = some (.var z) ∧
      a' = { a with dN := (v, .word bits' sg') :: a.dN, dU := z :: a.dU } := by
  unfold castOk at hok
  split at hok
  · next bits sg bits' sg' ht =>
    split at hok
    · next hc =>
      obtain ⟨hu, hv, -⟩ := hc
      simp only at hok
      split at hok
      · next he => cases he
      · next z zt cop ou bits'' he =>
        simp only [List.cons.injEq, and_true] at he
        subst he
        split at hok
        · next hc' =>
          obtain ⟨rfl, hci, hvu, hz, hvz⟩ := hc'
          cases hok
          exact ⟨z, zt, cop, ou, bits, sg, _, sg', rfl, ht, hu, hv, hci, valIs_eq hvu, hz, valIs_eq hvz, rfl⟩
        · cases hok
      · cases hok
    · cases hok
  · cases hok

/-- What `bitcastOk` accepts, as propositions. -/
theorem bitcastOk_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {g : FuncId}
    {args : Array Operand} {effs : Array EffectArg} {seg : List HStmt}
    (hok : bitcastOk P b r a v g args effs seg = some a') :
    ∃ f p res tyArgs t u, P.funcs[g]? = some f ∧ f.kind = .intrinsic .bitcast #[p] res tyArgs ∧ args = #[u] ∧
      effs = #[] ∧ wordTy? P p = some t ∧ castOk P b r a v u.value t res seg = some a' := by
  unfold bitcastOk at hok
  split at hok
  · next he =>
    split at hok
    · next ps res tyArgs u hk ha =>
      split at hok
      · next p hp =>
        simp only [Option.bind_eq_some_iff] at hok
        obtain ⟨t, ht, hok⟩ := hok
        simp only [Option.map_eq_some_iff] at hk
        obtain ⟨f, hf, hk⟩ := hk
        obtain ⟨ps⟩ := ps
        obtain ⟨args⟩ := args
        obtain ⟨effs⟩ := effs
        simp only at hp ha
        subst hp ha
        cases effs with
        | nil => exact ⟨f, p, res, tyArgs, t, u, hf, hk, rfl, rfl, ht, hok⟩
        | cons => simp at he
      · cases hok
    · cases hok
  · cases hok

/-- The arguments of a call of one operand, which holds `x`. -/
theorem mapM_value_one {fr : Frame} {u : Operand} {x : Value} (hx : fr.env[u.value]? = some (some x)) :
    (#[u].mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[x] := by
  rw [Array.mapM_eq_mapM_toList]
  simp [Fold.value_eq hx]

/-- C10 carried by nothing: the spec's cast (`hstep`, of a value that is no reference), `v` held as `u` is, `Inv` kept,
    the H environment unchanged. -/
theorem cast0_steps {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {W : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {v u : ValueId} {src dst : TypeId}
    {rest : List Frame} {w : World} (hok : castOk P b r a v u src dst [] = some a')
    (hinv : Inv W s base P b r fr env a)
    (hstep : ∀ x y, fr.env[u]? = some (some x) → (∀ ref, x ≠ .ref ref) → Fold.castP P src dst x = some y →
      StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v y).succ :: rest⟩ s w) :
    ∃ fr', Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧ fr'.block = fr.block ∧ fr'.stmt = fr.stmt + 1 ∧
      Inv W s base P b r fr' env a' := by
  obtain ⟨bits, sg, sg', ht, hb, hu, hv, hvu, rfl⟩ := castOk_nil hok
  obtain ⟨x, hx, hr⟩ := hinv.vals _ _ hu
  obtain ⟨y, hy, hry⟩ := cast0_rel ht hb hr
  have hxr : ∀ ref, x ≠ .ref ref := by
    rcases valRel_word_cases hr with ⟨n, rfl, -⟩ | ⟨c, rfl, -⟩ <;> intro ref h <;> cases h
  refine ⟨_, .single (hstep x y hx hxr hy), rfl, rfl,
    Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv (by rwa [hvu]) (fun k hk => hinv.rho _ _ hu k (hvu ▸ hk))⟩

/-- A statement no U instruction carries (A3, A4, A5, a fold): the spec's steps define its value, `Inv` kept, the H
    environment unchanged. -/
theorem tmpl0_steps {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {W : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement}
    {rest : List Frame} {w : World}
    (hok : tmplOk P b r a st [] = some a') (hinv : Inv W s base P b r fr env a) (hat : AtStmt fr blk st) :
    ∃ fr', Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧ fr'.block = fr.block ∧
      fr'.stmt = fr.stmt + 1 ∧ Inv W s base P b r fr' env a' := by
  obtain ⟨id, kind⟩ := st
  have hsz : ∀ {v : ValueId}, v < b.values.size → v < fr.env.size := fun h => hinv.envSize ▸ h
  cases kind with
  | store place op => simp [tmplOk, storeOk] at hok
  | «end» a => simp [tmplOk] at hok
  | checkIndex index array =>
    simp only [tmplOk, checkIndex0Ok, List.isEmpty_nil, ↓reduceIte] at hok
    cases hinfo : P.types[array]? with
    | none => simp [hinfo] at hok
    | some tinfo =>
      simp only [hinfo] at hok
      cases hk : tinfo.kind with
      | array elem len =>
        simp only [hk] at hok
        obtain ⟨hc, heq⟩ := Option.ite_none_right_eq_some.mp hok
        cases heq
        have hlt : ∃ n, (indexNat fr index : InterpM Env World Nat) = pure n ∧ n < len := by
          cases index with
          | const k =>
            simp only [decide_eq_true_eq] at hc
            exact ⟨k, rfl, hc⟩
          | value idx =>
            cases hcls : a.cls idx with
            | none => simp [hcls] at hc
            | some c =>
              cases c with
              | word bits sg =>
                cases sg with
                | true => simp [hcls] at hc
                | false =>
                  cases hval : r.val idx with
                  | none => simp [hcls, hval] at hc
                  | some op =>
                    cases op with
                    | var _ => simp [hcls, hval] at hc
                    | imm bits' k =>
                      simp only [hcls, hval, decide_eq_true_eq] at hc
                      obtain ⟨hb1, rfl, hkpow, hklen⟩ := hc
                      obtain ⟨x, hx, hr⟩ := hinv.vals _ _ hcls
                      rw [hval, Option.bind_some] at hr
                      rcases valRel_word_cases hr with ⟨n, rfl, hev, -, hf⟩ | ⟨_, _, -, h1⟩
                      · have hf' : 0 ≤ n ∧ n < (2 ^ bits' : Int) := by
                          simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true,
                            ↓reduceIte, decide_eq_true_eq] at hf
                          omega
                        have hpat : (Sem.IntTy.mk bits' false).pattern n = n.toNat := by
                          simp only [Sem.IntTy.pattern]
                          rw [Int.emod_eq_of_lt hf'.1 (by exact_mod_cast hf'.2)]
                        have hevk : evalOp env (.imm bits' k) = some (.int bits' k) := by
                          simp [evalOp]
                        rw [hevk, Option.some.injEq, Fe.Sonatina.H.Val.int.injEq] at hev
                        have hnat : n.toNat = k := by rw [← hpat, hev.2]
                        refine ⟨n.toNat, ?_, by rw [hnat]; exact hklen⟩
                        simp [indexNat, Fold.value_eq hx, hf'.1]
                      · omega
              | _ => simp [hcls] at hc
        obtain ⟨n, hn, hlt⟩ := hlt
        have hstep : StepTo P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
          unfold StepTo
          rw [step_atStmt P host hat]
          simp only [execStatement, statementWork, hn, pure_bind, typeInfo, hinfo, expectSome_some, hk, hlt,
            ↓reduceIte, next_eq hat.flags hat.block hat.stmt]
          rfl
        exact ⟨fr.succ, .single hstep, rfl, rfl, hinv.succ⟩
      | _ => simp [hk] at hok
  | drop => simp [tmplOk] at hok
  | define v e =>
    cases e
    all_goals simp only [tmplOk, loadOk, List.isEmpty_nil, ite_true] at hok
    all_goals try contradiction
    case forward op =>
      simp only [forwardOk] at hok
      split at hok
      · next c hin =>
        split at hok
        · next hc =>
          obtain ⟨hv, -, hveq⟩ := hc
          cases hok
          obtain ⟨x, hx, hr'⟩ := hinv.vals _ _ hin
          refine ⟨_, .single (stepTo_forward P host I hat hx (hsz hv)), rfl, rfl, ?_⟩
          refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv ?_ ?_
          · rwa [valEq_eq hveq]
          · intro k hk
            rw [valEq_eq hveq] at hk
            exact hinv.rho _ _ hin k hk
        · cases hok
      · cases hok
    case const c =>
      simp only [constOk] at hok
      split at hok
      · next cv cl hcv hcl0 =>
        split at hok
        · next hcond =>
          obtain ⟨hv, hrel⟩ := hcond
          cases hok
          cases cv with
          | unit =>
            simp only [constRel, Bool.and_eq_true, beq_iff_eq] at hrel
            obtain ⟨hcl, hvi⟩ := hrel
            refine ⟨_, .single <| stepTo_const P host I hat hcv (constValue_unit P host) (hsz hv), rfl, rfl, ?_⟩
            rw [hcl0, Option.some.injEq] at hcl
            subst hcl
            refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv ?_ ?_
            · rw [valIs_eq hvi]; trivial
            · intro k hk; rw [valIs_eq hvi] at hk; cases hk
          | tuple ty elems =>
            simp only [constRel, Bool.and_eq_true, beq_iff_eq] at hrel
            obtain ⟨⟨he, hcl⟩, hvi⟩ := hrel
            refine ⟨_, .single <| stepTo_const P host I hat hcv (constValue_empty P host he).1 (hsz hv), rfl, rfl,
              ?_⟩
            rw [hcl0, Option.some.injEq] at hcl
            subst hcl
            refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv ?_ ?_
            · rw [valIs_eq hvi]; trivial
            · intro k hk; rw [valIs_eq hvi] at hk; cases hk
          | «struct» ty elems =>
            simp only [constRel, Bool.and_eq_true, beq_iff_eq] at hrel
            obtain ⟨⟨he, hcl⟩, hvi⟩ := hrel
            refine ⟨_, .single <| stepTo_const P host I hat hcv (constValue_empty P host he).2 (hsz hv), rfl, rfl,
              ?_⟩
            rw [hcl0, Option.some.injEq] at hcl
            subst hcl
            refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv ?_ ?_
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
              rw [hcl0, Option.some.injEq] at hcl
              subst hcl
              refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv ?_ ?_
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
              rw [hcl0, Option.some.injEq] at hcl
              subst hcl
              refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv ?_ ?_
              · rw [valIs_eq hvi]
                exact ⟨rfl, rfl, rfl⟩
              · intro k hk; rw [valIs_eq hvi] at hk; cases hk
            · cases hrel
          | bytes => simp [constRel] at hrel
          | array => simp [constRel] at hrel
          | «enum» => simp [constRel] at hrel
        · cases hok
      · cases hok
    case scalarCast u dst =>
      split at hok
      · next a'' hc =>
        cases hok
        simp only [Option.bind_eq_some_iff] at hc
        obtain ⟨info, hinfo, hc⟩ := hc
        obtain ⟨-, -, -, -, -, -, hv, -⟩ := castOk_nil hc
        exact cast0_steps hc hinv fun x y hx _ hy =>
          Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h) (by simp [Fold.exprP, Fold.valP, hinfo, hx, hy])
            (hsz hv)
      · exact stmt0_fold hok hinv hat
    case call sp g args effs =>
      split at hok
      · next a'' hc =>
        cases hok
        obtain ⟨f, p, res, tyArgs, t, u, hf, hk, rfl, rfl, ht, hc⟩ := bitcastOk_cases hc
        obtain ⟨-, -, -, -, -, -, hv, -⟩ := castOk_nil hc
        exact cast0_steps hc hinv fun x y hx hxr hy =>
          Fold.stepTo_intrinsicP hat hf hk (mapM_value_one hx) (by simp [Fold.intrinsicP, wordTy?_arg ht hxr, hy])
            (hsz hv)
      · exact stmt0_fold hok hinv hat
    all_goals exact stmt0_fold hok hinv hat

/-! ## C2's builtins that read the call -/

theorem evmWordArgOk_cases {P : Program} {r : FnRec} {a : Abs} {p : TypeId} {x : Operand} {o : Fe.Sonatina.Operand}
    (h : evmWordArgOk P r a p x o = true) :
    ∃ t sg, wordTy? P p = some t ∧ a.cls x.value = some (.word 256 sg) ∧ r.val x.value = some o := by
  unfold evmWordArgOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hw, hcls⟩, hvo⟩ := h
  cases hwt : wordTy? P p with
  | none => simp [hwt] at hw
  | some t =>
    cases hc : a.cls x.value with
    | none => simp [hc] at hcls
    | some cl =>
      cases cl with
      | word bits sg =>
        simp only [hc] at hcls
        split at hcls
        · next hb => cases hb; exact ⟨t, sg, rfl, rfl, valIs_eq hvo⟩
        · cases hcls
      | _ => simp [hc] at hcls

/-- What `envOk` accepts, as propositions. -/
theorem envOk_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {g : FuncId}
    {args : Array Operand} {effs : Array EffectArg} {seg : List HStmt}
    (hok : envOk P b r a v g args effs seg = some a') :
    (∃ z zt eop ops f name ps res tyArgs, seg = [⟨[(z, zt)], .base (.evm eop ops)⟩] ∧ P.funcs[g]? = some f ∧
      f.kind = .intrinsic (.builtin name) ps res tyArgs ∧ effs = #[] ∧
      ((∃ cf, ctxBuiltin? name eop = some cf ∧ ps = #[] ∧ args = #[] ∧ ops = []) ∨
        (∃ p t x o sg, word1Builtin? name eop = true ∧ ps = #[p] ∧ args = #[x] ∧ ops = [o] ∧
          wordTy? P p = some t ∧ a.cls x.value = some (.word 256 sg) ∧ r.val x.value = some o) ∨
        (∃ p0 p1 p2 t0 t1 t2 x0 x1 x2 o0 o1 o2 sg0 sg1 sg2,
          word3Builtin? name eop = true ∧ ps = #[p0, p1, p2] ∧ args = #[x0, x1, x2] ∧ ops = [o0, o1, o2] ∧
          wordTy? P p0 = some t0 ∧ wordTy? P p1 = some t1 ∧ wordTy? P p2 = some t2 ∧
          a.cls x0.value = some (.word 256 sg0) ∧ a.cls x1.value = some (.word 256 sg1) ∧
          a.cls x2.value = some (.word 256 sg2) ∧
          r.val x0.value = some o0 ∧ r.val x1.value = some o1 ∧ r.val x2.value = some o2)) ∧
      intTy? P res = some ⟨256, false⟩ ∧ v < b.values.size ∧ z ∉ a.dU ∧ r.val v = some (.var z) ∧
      a' = { a with dN := (v, .word 256 false) :: a.dN, dU := z :: a.dU }) ∨
    (∃ o0 o1 f p0 p1 t0 t1 res tyArgs x0 x1 sg0 sg1,
      seg = [⟨[], .base (.evm .sstore [o0, o1])⟩] ∧ P.funcs[g]? = some f ∧
      f.kind = .intrinsic (.builtin .Sstore) #[p0, p1] res tyArgs ∧ args = #[x0, x1] ∧ effs = #[] ∧
      wordTy? P p0 = some t0 ∧ wordTy? P p1 = some t1 ∧
      a.cls x0.value = some (.word 256 sg0) ∧ a.cls x1.value = some (.word 256 sg1) ∧
      r.val x0.value = some o0 ∧ r.val x1.value = some o1 ∧
      v < b.values.size ∧ r.val v = none ∧ a' = { a with dN := (v, .erased) :: a.dN }) := by
  unfold envOk at hok
  split at hok
  · next z zt eop ops =>
    split at hok
    · next name ps res tyArgs hk =>
      simp only [Option.map_eq_some_iff] at hk
      obtain ⟨f, hf, hk⟩ := hk
      obtain ⟨⟨he, hm, hres, hv, -, hz, hvz⟩, hok⟩ := Option.ite_none_right_eq_some.mp hok
      cases hok
      have he' : effs = #[] := by simpa using he
      obtain ⟨ps⟩ := ps
      obtain ⟨args⟩ := args
      refine .inl ⟨z, zt, eop, ops, f, name, _, res, tyArgs, rfl, hf, hk, he', ?_, hres, hv, hz, valIs_eq hvz, rfl⟩
      simp only at hm
      split at hm
      · cases hc : ctxBuiltin? name eop with
        | none => simp [hc] at hm
        | some cf => exact .inl ⟨cf, rfl, rfl, rfl, rfl⟩
      · next p x o =>
        simp only [Bool.and_eq_true] at hm
        obtain ⟨hw, ha⟩ := hm
        obtain ⟨t, sg, ht, hcls, hvo⟩ := evmWordArgOk_cases ha
        exact .inr (.inl ⟨p, t, x, o, sg, hw, rfl, rfl, rfl, ht, hcls, hvo⟩)
      · next p0 p1 p2 x0 x1 x2 o0 o1 o2 =>
        simp only [Bool.and_eq_true] at hm
        obtain ⟨⟨⟨hw, ha0⟩, ha1⟩, ha2⟩ := hm
        obtain ⟨t0, sg0, ht0, hcls0, hvo0⟩ := evmWordArgOk_cases ha0
        obtain ⟨t1, sg1, ht1, hcls1, hvo1⟩ := evmWordArgOk_cases ha1
        obtain ⟨t2, sg2, ht2, hcls2, hvo2⟩ := evmWordArgOk_cases ha2
        exact .inr (.inr ⟨p0, p1, p2, t0, t1, t2, x0, x1, x2, o0, o1, o2, sg0, sg1, sg2, hw, rfl, rfl, rfl,
          ht0, ht1, ht2, hcls0, hcls1, hcls2, hvo0, hvo1, hvo2⟩)
      · cases hm
    · cases hok
  · next o0 o1 =>
    split at hok
    · next ps res tyArgs hk =>
      simp only [Option.map_eq_some_iff] at hk
      obtain ⟨f, hf, hk⟩ := hk
      split at hok
      · next p0 p1 x0 x1 hp ha =>
        obtain ⟨⟨he, ha0, ha1, hv, -, hv0⟩, hok⟩ := Option.ite_none_right_eq_some.mp hok
        cases hok
        have he' : effs = #[] := by simpa using he
        obtain ⟨ps⟩ := ps
        obtain ⟨args⟩ := args
        simp only at hp ha
        subst hp ha
        obtain ⟨t0, sg0, ht0, hcls0, hvo0⟩ := evmWordArgOk_cases ha0
        obtain ⟨t1, sg1, ht1, hcls1, hvo1⟩ := evmWordArgOk_cases ha1
        exact .inr ⟨o0, o1, f, p0, p1, t0, t1, res, tyArgs, x0, x1, sg0, sg1, rfl, hf, hk, rfl, he',
          ht0, ht1, hcls0, hcls1, hvo0, hvo1, hv, valIs_eq hv0, rfl⟩
      · cases hok
    · cases hok
  · cases hok

/-- The value of a pattern, as a pattern again: the pattern modulo the width. -/
theorem pattern_ofPattern_mod (t : Sem.IntTy) (p : Nat) : t.pattern (t.ofPattern p) = p % 2 ^ t.bits := by
  have h : t.ofPattern p = t.ofPattern (p % 2 ^ t.bits) := by simp [Sem.IntTy.ofPattern]
  rw [h, pattern_ofPattern' t (Nat.mod_lt _ (Nat.two_pow_pos _))]

/-- A host word as a value of an integer type. -/
theorem ofWord_int {ρ σ : Type} {P : Program} {res : TypeId} {t : Sem.IntTy} (fuel n : Nat) (h : intTy? P res = some t) :
    (ofWord P fuel res n : InterpM ρ σ Value) = pure (.int (t.ofPattern n)) := by
  obtain ⟨info, bits, sg, hi, hk, ht⟩ := intTy?_isSome (by rw [h]; rfl)
  rw [h] at ht
  cases ht
  rw [ofWord]
  simp [Fold.typeInfo_eq hi, hk]

theorem scalarArgsP_nil (P : Program) : Fold.scalarArgsP P #[] #[] = some (#[], #[]) := by
  simp only [Fold.scalarArgsP, List.zip_toArray, List.zip_nil_left, List.mapM_toArray, List.mapM_nil, map_pure,
    pure_bind, List.map_toArray, List.map_nil]
  rfl

theorem ctxBuiltin?_eq {name : Builtin} {eop : Fe.Sonatina.EvmOp} {cf : Fe.Host.Ctx}
    (h : ctxBuiltin? name eop = some cf) :
    (name = .Address ∧ eop = .address ∧ cf = .address) ∨
    (name = .Caller ∧ eop = .caller ∧ cf = .caller) ∨
    (name = .CallValue ∧ eop = .callValue ∧ cf = .callValue) ∨
    (name = .Origin ∧ eop = .origin ∧ cf = .origin) ∨
    (name = .GasPrice ∧ eop = .gasPrice ∧ cf = .gasPrice) ∨
    (name = .CoinBase ∧ eop = .coinbase ∧ cf = .coinBase) ∨
    (name = .Timestamp ∧ eop = .timestamp ∧ cf = .timestamp) ∨
    (name = .Number ∧ eop = .number ∧ cf = .number) ∨
    (name = .PrevRandao ∧ eop = .prevRandao ∧ cf = .prevRandao) ∨
    (name = .GasLimit ∧ eop = .gasLimit ∧ cf = .gasLimit) ∨
    (name = .ChainId ∧ eop = .chainId ∧ cf = .chainId) ∨
    (name = .BaseFee ∧ eop = .baseFee ∧ cf = .baseFee) ∨
    (name = .BlobBaseFee ∧ eop = .blobBaseFee ∧ cf = .blobBaseFee) ∨
    (name = .SelfBalance ∧ eop = .selfBalance ∧ cf = .selfBalance) ∨
    (name = .Gas ∧ eop = .gas ∧ cf = .gas) ∨
    (name = .CallDataSize ∧ eop = .calldataSize ∧ cf = .callDataSize) ∨
    (name = .CodeSize ∧ eop = .codeSize ∧ cf = .codeSize) ∨
    (name = .ReturnDataSize ∧ eop = .returnDataSize ∧ cf = .returnDataSize) := by
  cases name <;> simp only [ctxBuiltin?] at h
  all_goals first
    | cases h
    | (split at h <;> [ (cases h; simp) ; cases h ])

theorem word1Builtin?_eq {name : Builtin} {eop : Fe.Sonatina.EvmOp} (h : word1Builtin? name eop = true) :
    (name = .CallDataLoad ∧ eop = .calldataLoad) ∨
    (name = .Sload ∧ eop = .sload) ∨
    (name = .Balance ∧ eop = .balance) ∨
    (name = .BlockHash ∧ eop = .blockHash) ∨
    (name = .BlobHash ∧ eop = .blobHash) ∨
    (name = .ExtCodeSize ∧ eop = .extCodeSize) ∨
    (name = .ExtCodeHash ∧ eop = .extCodeHash) := by
  cases name <;> simp only [word1Builtin?] at h
  all_goals first
    | cases h
    | (split at h <;> [ simp ; cases h ])

theorem word3Builtin?_eq {name : Builtin} {eop : Fe.Sonatina.EvmOp} (h : word3Builtin? name eop = true) :
    (name = .AddMod ∧ eop = .addMod) ∨ (name = .MulMod ∧ eop = .mulMod) := by
  cases name <;> simp only [word3Builtin?] at h
  all_goals first
    | cases h
    | (split at h <;> [ simp ; cases h ])

theorem intrinsic_ctx {host : Fe.Host.Host Env World} {P : Program} {name : Builtin}
    {cf : Fe.Host.Ctx} {eop : Fe.Sonatina.EvmOp} {res : TypeId} {tyArgs : Array TypeId} {t : Sem.IntTy}
    (hc : ctxBuiltin? name eop = some cf) (h : intTy? P res = some t) :
    (intrinsic P host (.builtin name) #[] res tyArgs #[] : InterpM Env World Value) =
      (do let n ← liftHost (host.ctx cf); pure (.int (t.ofPattern n))) := by
  have hs := Fold.scalarArgsP_eq (ρ := Env) (σ := World) host false (scalarArgsP_nil P)
  have hne : ((#[] : Array TypeId).size != (#[] : Array Value).size) = false := rfl
  have h0 : ((#[] : Array TypeId)[0]? <|> some res) = some res := rfl
  rcases ctxBuiltin?_eq hc with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · unfold intrinsic
    simp only [hne, Bool.false_eq_true, ↓reduceIte, pure_bind, hs, h0, expectSome_some, ofWord_int _ _ h]

theorem intrinsic_word1 {host : Fe.Host.Host Env World} {P : Program} {name : Builtin}
    {eop : Fe.Sonatina.EvmOp} {p t res : TypeId} {tyArgs : Array TypeId} {tr : Sem.IntTy} {n : Int}
    (hw : word1Builtin? name eop = true) (ht : wordTy? P p = some t) (h : intTy? P res = some tr) :
    (intrinsic P host (.builtin name) #[p] res tyArgs #[.int n] : InterpM Env World Value) =
      (let q := (n % (wordMod : Int)).toNat
       match name with
       | .CallDataLoad => do let d ← liftHost (host.callDataRead q 32); pure (.int (tr.ofPattern (bytesNat d)))
       | .Sload => do let v ← liftHost (host.sload q); pure (.int (tr.ofPattern v))
       | .Balance => do let v ← liftHost (host.balance q); pure (.int (tr.ofPattern v))
       | .BlockHash => do let v ← liftHost (host.blockHash q); pure (.int (tr.ofPattern v))
       | .BlobHash => do let v ← liftHost (host.blobHash q); pure (.int (tr.ofPattern v))
       | .ExtCodeSize => do let v ← liftHost (host.extCodeSize q); pure (.int (tr.ofPattern v))
       | .ExtCodeHash => do let v ← liftHost (host.extCodeHash q); pure (.int (tr.ofPattern v))
       | _ => pure unitValue) := by
  obtain ⟨hsc, hsp⟩ := wordTy?_spec (n := n) ht
  have hs := Fold.scalarArgsP_eq (ρ := Env) (σ := World) host false hsp
  have hpeel := peelScalar_scalar (ρ := Env) (σ := World) P (P.types.size + 1) t (.int n) hsc
  rcases word1Builtin?_eq hw with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · unfold intrinsic
    simp [hs, toWord, hpeel, ofWord_int _ _ h]

theorem intrinsic_word3 {host : Fe.Host.Host Env World} {P : Program} {name : Builtin}
    {eop : Fe.Sonatina.EvmOp} {p0 p1 p2 t0 t1 t2 res : TypeId} {tyArgs : Array TypeId} {tr : Sem.IntTy}
    {n0 n1 n2 : Int} (hw : word3Builtin? name eop = true)
    (ht0 : wordTy? P p0 = some t0) (ht1 : wordTy? P p1 = some t1) (ht2 : wordTy? P p2 = some t2)
    (h : intTy? P res = some tr) :
    (intrinsic P host (.builtin name) #[p0, p1, p2] res tyArgs #[.int n0, .int n1, .int n2] :
        InterpM Env World Value) =
      pure (.int (tr.ofPattern (let a := (n0 % (wordMod : Int)).toNat
        let b := (n1 % (wordMod : Int)).toNat
        let m := (n2 % (wordMod : Int)).toNat
        if m = 0 then 0 else if name = .AddMod then (a + b) % m else (a * b) % m))) := by
  obtain ⟨hsc0, hsc1, hsc2, hsp⟩ := wordTy?_spec3 (n0 := n0) (n1 := n1) (n2 := n2) ht0 ht1 ht2
  have hs := Fold.scalarArgsP_eq (ρ := Env) (σ := World) host false hsp
  have hp0 := peelScalar_scalar (ρ := Env) (σ := World) P (P.types.size + 1) t0 (.int n0) hsc0
  have hp1 := peelScalar_scalar (ρ := Env) (σ := World) P (P.types.size + 1) t1 (.int n1) hsc1
  have hp2 := peelScalar_scalar (ρ := Env) (σ := World) P (P.types.size + 1) t2 (.int n2) hsc2
  rcases word3Builtin?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · unfold intrinsic
    simp [hs, toWord, hp0, hp1, hp2, ofWord_int _ _ h]

theorem intrinsic_sstore {host : Fe.Host.Host Env World} {P : Program} {p0 p1 t0 t1 res : TypeId}
    {tyArgs : Array TypeId} {n0 n1 : Int} (ht0 : wordTy? P p0 = some t0) (ht1 : wordTy? P p1 = some t1) :
    (intrinsic P host (.builtin .Sstore) #[p0, p1] res tyArgs #[.int n0, .int n1] : InterpM Env World Value) =
      (do liftHost (host.sstore (n0 % (wordMod : Int)).toNat (n1 % (wordMod : Int)).toNat); pure unitValue) := by
  obtain ⟨hsc0, -⟩ := wordTy?_spec (n := n0) ht0
  obtain ⟨hsc1, -⟩ := wordTy?_spec (n := n1) ht1
  have hsp := wordTy?_spec2 (n := n0) (m := n1) ht0 ht1
  have hs := Fold.scalarArgsP_eq (ρ := Env) (σ := World) host false hsp
  have hp0 := peelScalar_scalar (ρ := Env) (σ := World) P (P.types.size + 1) t0 (.int n0) hsc0
  have hp1 := peelScalar_scalar (ρ := Env) (σ := World) P (P.types.size + 1) t1 (.int n1) hsc1
  unfold intrinsic
  simp [hs, toWord, hp0, hp1]

def nonHaltBuiltin : Builtin → Bool
  | .ReturnData | .ReturnWord | .Stop | .SelfDestruct => false
  | _ => true

/-- `define v = call g(args)` of a non-halting builtin, whose run gives `x` and world `w'`: one step, `v` defined as `x`. -/
theorem stepTo_builtin {host : Fe.Host.Host Env World} {I : ExecutionEnv} {P : Program} {fr : Frame} {blk : Block}
    {id v : Nat} {sp : String} {g : FuncId} {args : Array Operand} {f : Func} {name : Builtin}
    {ps : Array TypeId} {res : TypeId} {tyArgs : Array TypeId} {argv : Array Value}
    {ps' : Array TypeId} {av' : Array Value} {x : Value}
    {rest : List Frame} {s : InterpState} {w w' : World}
    (h : AtStmt fr blk ⟨id, .define v (.call sp g args #[])⟩) (hg : P.funcs[g]? = some f)
    (hk : f.kind = .intrinsic (.builtin name) ps res tyArgs) (hn : nonHaltBuiltin name = true)
    (ha : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv)
    (hs : (scalarArgs P host false ps argv : InterpM Env World (Array TypeId × Array Value)) = pure (ps', av'))
    (hx : (((intrinsic P host (.builtin name) ps res tyArgs argv : InterpM Env World Value).run s).run).exec I w =
      some (.ok (.ok (x, s), w')))
    (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v x).succ :: rest⟩ s w' := by
  unfold StepTo
  rw [step_atStmt P host h]
  cases name <;> simp only [nonHaltBuiltin, Bool.false_eq_true] at hn <;>
  · simp only [execStatement, statementWork, hg, expectSome_some, pure_bind, ha, hk, hs, define_eq hv]
    simp only [go_map, go_bind, Fe.M.exec_bind, hx]
    simp [next_eq (fr := fr.setVal v x) h.flags h.block h.stmt]

/-- `define v = call g(args)` of a non-halting builtin that fails with exit `e`: `StepExits` with `e`. -/
theorem stepExits_builtin {host : Fe.Host.Host Env World} {I : ExecutionEnv} {P : Program} {fr : Frame} {blk : Block}
    {id v : Nat} {sp : String} {g : FuncId} {args : Array Operand} {f : Func} {name : Builtin}
    {ps : Array TypeId} {res : TypeId} {tyArgs : Array TypeId} {argv : Array Value}
    {ps' : Array TypeId} {av' : Array Value}
    {rest : List Frame} {s : InterpState} {w : World} {e : Exit World}
    (h : AtStmt fr blk ⟨id, .define v (.call sp g args #[])⟩) (hg : P.funcs[g]? = some f)
    (hk : f.kind = .intrinsic (.builtin name) ps res tyArgs) (hn : nonHaltBuiltin name = true)
    (ha : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv)
    (hs : (scalarArgs P host false ps argv : InterpM Env World (Array TypeId × Array Value)) = pure (ps', av'))
    (hx : (((intrinsic P host (.builtin name) ps res tyArgs argv : InterpM Env World Value).run s).run).exec I w =
      some (.error e)) :
    StepExits P host I ⟨fr :: rest⟩ s w e := by
  unfold StepExits
  rw [step_atStmt P host h]
  cases name <;> simp only [nonHaltBuiltin, Bool.false_eq_true] at hn <;>
  · simp only [execStatement, statementWork, hg, expectSome_some, pure_bind, ha, hk, hs]
    simp only [go_map, go_bind, Fe.M.exec_bind, hx]

/-- EVMLean's 32 bytes at `q` are the interpreter's. -/
theorem readBytes_32 (cd : ByteArray) (q : Nat) : cd.readBytes q 32 = cd.readWithPadding q 32 := by
  have hl : ∀ l : List UInt8, l.length = cd.size → (l.drop q).take 32 =
      if q ≥ cd.size then [] else (l.drop q).take (min 32 cd.size) := by
    intro l hl
    split
    · rw [List.drop_eq_nil_of_le (by omega), List.take_nil]
    · rw [List.take_eq_take_iff, List.length_drop, hl]
      omega
  have hr : (if q < 2 ^ 64 && 32 < 2 ^ 64 then cd.copySlice q ByteArray.empty 0 32
      else (⟨⟨(cd.toList.drop q).take 32⟩⟩ : ByteArray)) = cd.readWithoutPadding q 32 := by
    apply Fe.EVM.bytes_ext
    have hcl : cd.data.toList.length = cd.size := Array.length_toList
    have h1 := hl _ hcl
    unfold ByteArray.readWithoutPadding
    split <;> split <;>
      simp_all [ByteArray.data_copySlice, Array.toList_extract, List.extract, ByteArray.extract,
        Reasoning.Theory.byteArray_toList_eq]
  unfold ByteArray.readBytes ByteArray.readWithPadding
  simp only [hr]

/-- The word of 32 bytes, as `calldataload` reads it, against the interpreter's number of them. -/
theorem uInt256OfByteArray_toNat (d : ByteArray) : (uInt256OfByteArray d).toNat = bytesNat d % 2 ^ 256 := by
  rw [Reasoning.Theory.uInt256OfByteArray_eq, Fe.EVM.bytesNat_eq]
  rfl

theorem stepInst_evm0 {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {eop : Fe.Sonatina.EvmOp} {m : FeM UInt256} {u : UInt256}
    (har : eop.arity = some (0, 1)) (hm : eop.memFree = true)
    (hrun : eop.run [] = (do let v ← m; return [.int 256 v.toNat]))
    (hx : m.exec I st.world = some (.ok (u, st.world))) :
    stepInst c I env st (.base (.evm eop [])) = .ok [.int 256 u.toNat] st := by
  simp [stepInst, Fe.Sonatina.H.evmH, har, hm, Fe.Sonatina.H.liftFe, hrun, hx,
    Fe.Sonatina.H.ofSonatina]

theorem stepInst_evm1 {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {eop : Fe.Sonatina.EvmOp} {o : Fe.Sonatina.Operand} {q : Nat} {m : UInt256 → FeM UInt256} {u : UInt256}
    (har : eop.arity = some (1, 1)) (hm : eop.memFree = true)
    (ho : evalOp env o = some (.int 256 q))
    (hrun : ∀ x, eop.run [x] = (do let v ← m x; return [.int 256 v.toNat]))
    (hx : (m (.ofNat q)).exec I st.world = some (.ok (u, st.world))) :
    stepInst c I env st (.base (.evm eop [o])) = .ok [.int 256 u.toNat] st := by
  simp [stepInst, ho, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.evmH, har, hm, Fe.Sonatina.H.liftFe,
    hrun, hx, Fe.Sonatina.H.State.uword, Fe.Sonatina.H.State.word,
    Fe.Sonatina.H.Val.word, Fe.Sonatina.H.ofSonatina]

theorem stepInst_ctx_noGas {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {name : Builtin} {cf : Fe.Host.Ctx} {eop : Fe.Sonatina.EvmOp}
    (hc : ctxBuiltin? name eop = some cf) (hng : name ≠ .Gas) :
    ∃ (u : UInt256), stepInst c I env st (.base (.evm eop [])) = .ok [.int 256 u.toNat] st ∧
      ∀ {regionLen creations w}, WorldRel w st →
        ((specHost regionLen creations).ctx cf).exec I w = some (.ok (u.toNat, w)) := by
  rcases ctxBuiltin?_eq hc with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => exact absurd rfl hng
  all_goals
    refine ⟨_, stepInst_evm0 rfl rfl rfl (by simp [Fe.EVM.selfAddress, Fe.EVM.caller, Fe.EVM.callvalue,
      Fe.EVM.origin, Fe.EVM.gasprice, Fe.EVM.coinbase, Fe.EVM.timestamp, Fe.EVM.blockNumber, Fe.EVM.prevrandao,
      Fe.EVM.gaslimit, Fe.EVM.chainid, Fe.EVM.basefee, Fe.EVM.blobbasefee, Fe.EVM.selfbalance,
      Fe.EVM.calldatasize, Fe.EVM.codesize, Fe.EVM.returndatasize]; rfl), fun hrel => ?_⟩
    obtain ⟨ha, -, hrd, -⟩ := hrel
    unfold specHost
    simp [Fe.EVM.selfAddress, Fe.EVM.caller, Fe.EVM.callvalue, Fe.EVM.origin, Fe.EVM.gasprice,
      Fe.EVM.coinbase, Fe.EVM.timestamp, Fe.EVM.blockNumber, Fe.EVM.prevrandao, Fe.EVM.gaslimit,
      Fe.EVM.chainid, Fe.EVM.basefee, Fe.EVM.blobbasefee, Fe.EVM.selfbalance, Fe.EVM.calldatasize,
      Fe.EVM.codesize, Fe.EVM.returndatasize, ha, hrd]

theorem ctxBuiltin_gas {eop : Fe.Sonatina.EvmOp} {cf : Fe.Host.Ctx} (h : ctxBuiltin? .Gas eop = some cf) :
    eop = .gas ∧ cf = .gas := by
  cases eop <;> simp only [ctxBuiltin?] at h <;> cases h; exact ⟨rfl, rfl⟩

theorem stepInst_gas {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State} :
    (∀ vals st', stepInst c I env st (.base (.evm .gas [])) = .ok vals st' →
      ∃ sup rest, st.world.feed = sup :: rest ∧ vals = [.int 256 sup.gas.toNat] ∧
        st' = { st with world := { st.world with feed := rest } }) ∧
    (∀ e, stepInst c I env st (.base (.evm .gas [])) ≠ .exit e) ∧
    stepInst c I env st (.base (.evm .gas [])) ≠ .ub := by
  cases hf : st.world.feed with
  | nil =>
    simp [stepInst, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity, Fe.Sonatina.EvmOp.memFree,
      Fe.Sonatina.H.liftFe, Fe.Sonatina.EvmOp.run, Fe.EVM.gas, Fe.EVM.next, hf]
  | cons sup rest =>
    simp [stepInst, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity, Fe.Sonatina.EvmOp.memFree,
      Fe.Sonatina.H.liftFe, Fe.Sonatina.EvmOp.run, Fe.EVM.gas, Fe.EVM.next, hf,
      Fe.Sonatina.word, Fe.Sonatina.H.ofSonatina]

theorem stepInst_word1 {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {name : Builtin} {eop : Fe.Sonatina.EvmOp} {o : Fe.Sonatina.Operand} {q : Nat}
    (hw : word1Builtin? name eop = true) (hq : q < 2 ^ 256) (ho : evalOp env o = some (.int 256 q)) :
    ∃ u : UInt256, stepInst c I env st (.base (.evm eop [o])) = .ok [.int 256 u.toNat] st ∧
      ∀ {regionLen creations w}, WorldRel w st →
        let m : Fe.M Env World Nat := match name with
          | .CallDataLoad => do let d ← (specHost regionLen creations).callDataRead q 32; pure (bytesNat d % 2 ^ 256)
          | .Sload => (specHost regionLen creations).sload q
          | .Balance => (specHost regionLen creations).balance q
          | .BlockHash => (specHost regionLen creations).blockHash q
          | .BlobHash => (specHost regionLen creations).blobHash q
          | .ExtCodeSize => (specHost regionLen creations).extCodeSize q
          | .ExtCodeHash => (specHost regionLen creations).extCodeHash q
          | _ => pure 0
        m.exec I w = some (.ok (u.toNat, w)) := by
  rcases word1Builtin?_eq hw with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    refine ⟨_, stepInst_evm1 rfl rfl ho (fun _ => rfl) (by
      simp [Fe.EVM.calldataload, Fe.EVM.sload, Fe.EVM.balance, Fe.EVM.blockhash,
        Fe.EVM.blobhash, Fe.EVM.extcodesize, Fe.EVM.extcodehash]
      try (rw [← apply_ite (pure : UInt256 → FeM UInt256)]; simp)
      rfl),
      fun hrel => ?_⟩
    obtain ⟨ha, -⟩ := hrel
    unfold specHost
    try simp [ha, readBytes_32, uInt256OfByteArray_toNat, Fe.EVM.sload, Fe.EVM.balance,
      Fe.EVM.blockhash, Fe.EVM.blobhash, Fe.EVM.extcodesize, Fe.EVM.extcodehash,
      UInt256.toNat_ofNat_of_lt hq]
    try (by_cases hbh : I.header.number ≤ q ∨ q + 256 < I.header.number <;> simp [hbh])

theorem uInt256_addMod_toNat {a b n : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hn : n < 2 ^ 256) :
    (UInt256.addMod (.ofNat a) (.ofNat b) (.ofNat n)).toNat = if n = 0 then 0 else (a + b) % n := by
  have hua : (UInt256.ofNat a).toNat = a := UInt256.toNat_ofNat_of_lt ha
  have hub : (UInt256.ofNat b).toNat = b := UInt256.toNat_ofNat_of_lt hb
  have hun : (UInt256.ofNat n).toNat = n := UInt256.toNat_ofNat_of_lt hn
  unfold UInt256.addMod UInt256.eq0
  by_cases hn0 : n = 0
  · subst hn0; simp [hun]; rfl
  · have hne : (UInt256.ofNat n == ⟨0⟩) = false := Bool.eq_false_iff.mpr fun h => by
      have hv : (UInt256.ofNat n).val = (0 : Fin UInt256.size) := eq_of_beq (by exact h)
      exact hn0 (hun ▸ congrArg Fin.val hv)
    have hmod : (a + b) % n < 2 ^ 256 := lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)) hn
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hn0]
    change (UInt256.ofNat (((UInt256.ofNat a).val.toNat + (UInt256.ofNat b).val.toNat) %
      (UInt256.ofNat n).toNat)).toNat = (a + b) % n
    have hvalA : (UInt256.ofNat a).val.toNat = a := hua
    have hvalB : (UInt256.ofNat b).val.toNat = b := hub
    rw [hvalA, hvalB, hun, UInt256.toNat_ofNat_of_lt hmod]

theorem uInt256_mulMod_toNat {a b n : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hn : n < 2 ^ 256) :
    (UInt256.mulMod (.ofNat a) (.ofNat b) (.ofNat n)).toNat = if n = 0 then 0 else (a * b) % n := by
  have hua : (UInt256.ofNat a).toNat = a := UInt256.toNat_ofNat_of_lt ha
  have hub : (UInt256.ofNat b).toNat = b := UInt256.toNat_ofNat_of_lt hb
  have hun : (UInt256.ofNat n).toNat = n := UInt256.toNat_ofNat_of_lt hn
  unfold UInt256.mulMod UInt256.eq0
  by_cases hn0 : n = 0
  · subst hn0; simp [hun]; rfl
  · have hne : (UInt256.ofNat n == ⟨0⟩) = false := Bool.eq_false_iff.mpr fun h => by
      have hv : (UInt256.ofNat n).val = (0 : Fin UInt256.size) := eq_of_beq (by exact h)
      exact hn0 (hun ▸ congrArg Fin.val hv)
    have hmod : (a * b) % n < 2 ^ 256 := lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)) hn
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hn0]
    change (UInt256.ofNat (((UInt256.ofNat a).val.toNat * (UInt256.ofNat b).val.toNat) %
      (UInt256.ofNat n).toNat)).toNat = (a * b) % n
    have hvalA : (UInt256.ofNat a).val.toNat = a := hua
    have hvalB : (UInt256.ofNat b).val.toNat = b := hub
    rw [hvalA, hvalB, hun, UInt256.toNat_ofNat_of_lt hmod]

theorem stepInst_word3 {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {name : Builtin} {eop : Fe.Sonatina.EvmOp} {o0 o1 o2 : Fe.Sonatina.Operand} {q0 q1 q2 : Nat}
    (hw : word3Builtin? name eop = true) (hq0 : q0 < 2 ^ 256) (hq1 : q1 < 2 ^ 256) (hq2 : q2 < 2 ^ 256)
    (ho0 : evalOp env o0 = some (.int 256 q0)) (ho1 : evalOp env o1 = some (.int 256 q1))
    (ho2 : evalOp env o2 = some (.int 256 q2)) :
    let u := if q2 = 0 then 0 else if name = .AddMod then (q0 + q1) % q2 else (q0 * q1) % q2
    u < 2 ^ 256 ∧ stepInst c I env st (.base (.evm eop [o0, o1, o2])) = .ok [.int 256 u] st := by
  have hu : (if q2 = 0 then 0 else if name = .AddMod then (q0 + q1) % q2 else (q0 * q1) % q2) < 2 ^ 256 := by
    split
    · decide
    · next hne =>
      split
      · exact lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) hq2
      · exact lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hne)) hq2
  refine ⟨hu, ?_⟩
  rcases word3Builtin?_eq hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp [stepInst, ho0, ho1, ho2, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity,
      Fe.Sonatina.EvmOp.memFree, Fe.Sonatina.H.liftFe, Fe.Sonatina.EvmOp.run, Fe.Sonatina.H.State.uword,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.word, Fe.Sonatina.H.ofSonatina,
      uInt256_addMod_toNat hq0 hq1 hq2, uInt256_mulMod_toNat hq0 hq1 hq2]

theorem stepInst_sstore_ops {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {o0 o1 : Fe.Sonatina.Operand} {a y : Nat}
    (h0 : evalOp env o0 = some (.int 256 a)) (h1 : evalOp env o1 = some (.int 256 y)) :
    stepInst c I env st (.base (.evm .sstore [o0, o1])) =
      if I.perm then
        .ok [] { st with world := { st.world with
          accounts := storeWord I.codeOwner st.world.accounts (UInt256.ofNat a) (UInt256.ofNat y) } }
      else .exit .static := by
  have hm : [o0, o1].mapM (evalOp env) = some [.int 256 a, .int 256 y] := by
    simp [List.mapM_cons, h0, h1]
  simp only [stepInst, hm]
  by_cases hperm : I.perm = true <;>
  simp [hperm, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.evmH, Fe.Sonatina.EvmOp.arity,
    Fe.Sonatina.EvmOp.memFree, Fe.Sonatina.H.liftFe, Fe.Sonatina.EvmOp.run, exec_sstore,
    Fe.Sonatina.H.State.uword, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]

theorem env_inst_shape {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {g : FuncId}
    {args : Array Operand} {effs : Array EffectArg} {i : HStmt}
    (hok : envOk P b r a v g args effs [i] = some a') :
    ∃ eop ops, i.inst = .base (.evm eop ops) := by
  rcases envOk_cases hok with ⟨z, zt, eop, ops, -, -, -, -, -, hseg, -⟩ | ⟨o0, o1, -, -, -, -, -, -, -, -, -, -, -, hseg, -⟩
  all_goals
    simp only [List.cons.injEq, and_true] at hseg
    subst hseg
    exact ⟨_, _, rfl⟩

theorem env_noUb {W : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {a a' : Abs} {v : ValueId} {g : FuncId} {args : Array Operand} {effs : Array EffectArg} {i : HStmt}
    {c : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {hs : Fe.Sonatina.H.State}
    (hok : envOk P b r a v g args effs [i] = some a') (hinv : Inv W s base P b r fr env a) :
    stepInst c I env hs i.inst ≠ .ub := by
  rcases envOk_cases hok with ⟨z, zt, eop, ops, f, name, ps, res, tyArgs, hseg, -, -, -, hcase, -⟩ |
      ⟨o0, o1, f, p0, p1, t0, t1, res, tyArgs, x0, x1, sg0, sg1, hseg, -, -, -, -, _, _, hcl0, hcl1, hvo0, hvo1, -⟩ <;>
    (simp only [List.cons.injEq, and_true] at hseg; subst hseg)
  · rcases hcase with ⟨cf, hcf, rfl, rfl, rfl⟩ |
        ⟨p, t, x, o, sg, hw, rfl, rfl, rfl, ht, hcl, hvo⟩ |
        ⟨p0, p1, p2, t0, t1, t2, x0, x1, x2, o0, o1, o2, sg0, sg1, sg2, hw, rfl, rfl, rfl,
          ht0, ht1, ht2, hcl0, hcl1, hcl2, hvo0, hvo1, hvo2⟩
    · by_cases hng : name = .Gas
      · subst hng
        obtain ⟨rfl, rfl⟩ := ctxBuiltin_gas hcf
        exact stepInst_gas.2.2
      · obtain ⟨u, hi, -⟩ := stepInst_ctx_noGas (c := c) (I := I) (env := env) (st := hs) hcf hng
        rw [hi]; simp
    · obtain ⟨y, -, hr⟩ := hinv.vals _ _ hcl
      rw [hvo, Option.bind_some] at hr
      obtain ⟨n, rfl, hev⟩ := valRel_word256 hr
      obtain ⟨u, hi, -⟩ := stepInst_word1 (c := c) (I := I) (st := hs) hw (Sem.IntTy.pattern_lt ⟨256, sg⟩ n) hev
      rw [hi]; simp
    · obtain ⟨y0, -, hr0⟩ := hinv.vals _ _ hcl0
      obtain ⟨y1, -, hr1⟩ := hinv.vals _ _ hcl1
      obtain ⟨y2, -, hr2⟩ := hinv.vals _ _ hcl2
      rw [hvo0, Option.bind_some] at hr0
      rw [hvo1, Option.bind_some] at hr1
      rw [hvo2, Option.bind_some] at hr2
      obtain ⟨n0, rfl, hev0⟩ := valRel_word256 hr0
      obtain ⟨n1, rfl, hev1⟩ := valRel_word256 hr1
      obtain ⟨n2, rfl, hev2⟩ := valRel_word256 hr2
      obtain ⟨-, hi⟩ := stepInst_word3 (c := c) (I := I) (st := hs) hw
        (Sem.IntTy.pattern_lt ⟨256, sg0⟩ n0) (Sem.IntTy.pattern_lt ⟨256, sg1⟩ n1) (Sem.IntTy.pattern_lt ⟨256, sg2⟩ n2)
        hev0 hev1 hev2
      rw [hi]; simp
  · obtain ⟨y0, -, hr0⟩ := hinv.vals _ _ hcl0
    obtain ⟨y1, -, hr1⟩ := hinv.vals _ _ hcl1
    rw [hvo0, Option.bind_some] at hr0
    rw [hvo1, Option.bind_some] at hr1
    obtain ⟨n0, rfl, hev0⟩ := valRel_word256 hr0
    obtain ⟨n1, rfl, hev1⟩ := valRel_word256 hr1
    rw [stepInst_sstore_ops hev0 hev1]
    split <;> simp

theorem env_exit {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {W : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs}
    {blk : Block} {id v : Nat} {sp : String} {g : FuncId} {args : Array Operand} {effs : Array EffectArg} {i : HStmt}
    {rest : List Frame} {w : World} {c : Fe.Sonatina.H.Ctx} {hs : Fe.Sonatina.H.State} {e : Exit World}
    (hok : envOk P b r a v g args effs [i] = some a') (hinv : Inv W s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.call sp g args effs)⟩) (hi : stepInst c I env hs i.inst = .exit e) :
    ∃ e', (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s' w' ∧
      StepExits P (specHost regionLen creations) I m s' w' e') ∧ ExitRel e e' := by
  rcases envOk_cases hok with ⟨z, zt, eop, ops, f, name, ps, res, tyArgs, hseg, -, -, -, hcase, -⟩ |
      ⟨o0, o1, f, p0, p1, t0, t1, res, tyArgs, x0, x1, sg0, sg1, hseg, hf, hk, rfl, rfl, ht0, ht1,
        hcl0, hcl1, hvo0, hvo1, -⟩ <;>
    (simp only [List.cons.injEq, and_true] at hseg; subst hseg)
  · rcases hcase with ⟨cf, hcf, rfl, rfl, rfl⟩ |
        ⟨p, t, x, o, sg, hw, rfl, rfl, rfl, ht, hcl, hvo⟩ |
        ⟨p0, p1, p2, t0, t1, t2, x0, x1, x2, o0, o1, o2, sg0, sg1, sg2, hw, rfl, rfl, rfl,
          ht0, ht1, ht2, hcl0, hcl1, hcl2, hvo0, hvo1, hvo2⟩
    · by_cases hng : name = .Gas
      · subst hng
        obtain ⟨rfl, rfl⟩ := ctxBuiltin_gas hcf
        exact absurd hi (stepInst_gas.2.1 e)
      · obtain ⟨u, hi', -⟩ := stepInst_ctx_noGas (c := c) (I := I) (env := env) (st := hs) hcf hng
        rw [hi'] at hi; cases hi
    · obtain ⟨y, -, hr⟩ := hinv.vals _ _ hcl
      rw [hvo, Option.bind_some] at hr
      obtain ⟨n, rfl, hev⟩ := valRel_word256 hr
      obtain ⟨u, hi', -⟩ := stepInst_word1 (c := c) (I := I) (st := hs) hw (Sem.IntTy.pattern_lt ⟨256, sg⟩ n) hev
      rw [hi'] at hi; cases hi
    · obtain ⟨y0, -, hr0⟩ := hinv.vals _ _ hcl0
      obtain ⟨y1, -, hr1⟩ := hinv.vals _ _ hcl1
      obtain ⟨y2, -, hr2⟩ := hinv.vals _ _ hcl2
      rw [hvo0, Option.bind_some] at hr0
      rw [hvo1, Option.bind_some] at hr1
      rw [hvo2, Option.bind_some] at hr2
      obtain ⟨n0, rfl, hev0⟩ := valRel_word256 hr0
      obtain ⟨n1, rfl, hev1⟩ := valRel_word256 hr1
      obtain ⟨n2, rfl, hev2⟩ := valRel_word256 hr2
      obtain ⟨-, hi'⟩ := stepInst_word3 (c := c) (I := I) (st := hs) hw
        (Sem.IntTy.pattern_lt ⟨256, sg0⟩ n0) (Sem.IntTy.pattern_lt ⟨256, sg1⟩ n1) (Sem.IntTy.pattern_lt ⟨256, sg2⟩ n2)
        hev0 hev1 hev2
      rw [hi'] at hi; cases hi
  · obtain ⟨y0, hy0, hr0⟩ := hinv.vals _ _ hcl0
    obtain ⟨y1, hy1, hr1⟩ := hinv.vals _ _ hcl1
    rw [hvo0, Option.bind_some] at hr0
    rw [hvo1, Option.bind_some] at hr1
    obtain ⟨n0, rfl, hev0⟩ := valRel_word256 hr0
    obtain ⟨n1, rfl, hev1⟩ := valRel_word256 hr1
    rw [stepInst_sstore_ops hev0 hev1] at hi
    by_cases hperm : I.perm = true
    · simp [hperm] at hi
    · simp only [hperm, Bool.false_eq_true, ite_false, IRes.exit.injEq] at hi
      subst hi
      have ha : (#[x0, x1].mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[.int n0, .int n1] := by
        rw [Array.mapM_eq_mapM_toList]
        simp [Frame.value, hy0, hy1]
      have hx : (((intrinsic P (specHost regionLen creations) (.builtin .Sstore) #[p0, p1] res tyArgs
          #[.int n0, .int n1] : InterpM Env World Value).run s).run).exec I w = some (.error .static) := by
        rw [intrinsic_sstore ht0 ht1, go_bind, Fe.M.exec_bind, go_liftHost, Fe.M.exec_bind]
        simp [specHost_sstore, exec_sstore, hperm]
      exact ⟨.static, ⟨_, s, w, .refl _ _ _, stepExits_builtin hat hf hk rfl ha (Fold.scalarArgsP_eq _ false (wordTy?_spec2 ht0 ht1)) hx⟩, .static⟩

theorem env_step {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {W : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env env' : HEnv} {a a' : Abs}
    {blk : Block} {id v : Nat} {sp : String} {g : FuncId} {args : Array Operand} {effs : Array EffectArg} {i : HStmt}
    {rest : List Frame} {w : World} {c : Fe.Sonatina.H.Ctx} {structs : List (String × List Fe.Sonatina.Ty)}
    {hs hs' : Fe.Sonatina.H.State} {vals : List Fe.Sonatina.H.Val}
    (hok : envOk P b r a v g args effs [i] = some a') (hinv : Inv W s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.call sp g args effs)⟩) (hrel : StRel W s w hs)
    (hi : stepInst c I env hs i.inst = .ok vals hs') (hb : bindVals structs env i.dsts vals = some env') :
    ∃ fr' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w' ∧
      fr'.block = fr.block ∧ fr'.stmt = fr.stmt + 1 ∧ Inv W s base P b r fr' env' a' ∧ StRel W s w' hs' := by
  rcases envOk_cases hok with ⟨z, zt, eop, ops, f, name, ps, res, tyArgs, hseg, hf, hk, rfl, hcase, hres, hv, hz, hvz, rfl⟩ |
      ⟨o0, o1, f, p0, p1, t0, t1, res, tyArgs, x0, x1, sg0, sg1, hseg, hf, hk, rfl, rfl, ht0, ht1,
        hcl0, hcl1, hvo0, hvo1, hv, hv0, rfl⟩ <;>
    (simp only [List.cons.injEq, and_true] at hseg; subst hseg)
  · have hv' : v < fr.env.size := hinv.envSize ▸ hv
    rcases hcase with ⟨cf, hcf, rfl, rfl, rfl⟩ |
        ⟨p, t, x, o, sg, hw, rfl, rfl, rfl, ht, hcl, hvo⟩ |
        ⟨p0, p1, p2, t0, t1, t2, x0, x1, x2, o0, o1, o2, sg0, sg1, sg2, hw, rfl, rfl, rfl,
          ht0, ht1, ht2, hcl0, hcl1, hcl2, hvo0, hvo1, hvo2⟩
    · by_cases hng : name = .Gas
      · subst hng
        obtain ⟨rfl, rfl⟩ := ctxBuiltin_gas hcf
        obtain ⟨sup, frest, hfeed, rfl, rfl⟩ := stepInst_gas.1 vals hs' hi
        have henv' := bindVals_one hb
        subst henv'
        have hwfeed : w.feed = sup :: frest := hrel.world.2.2.2.1.trans hfeed
        let xval : Value := .int ((Sem.IntTy.mk 256 false).ofPattern sup.gas.toNat)
        have hx : (((intrinsic P (specHost regionLen creations) (.builtin .Gas) #[] res tyArgs
            #[] : InterpM Env World Value).run s).run).exec I w =
            some (.ok (.ok (xval, s), { w with feed := frest })) := by
          rw [intrinsic_ctx hcf hres, go_bind, Fe.M.exec_bind, go_liftHost, Fe.M.exec_bind]
          unfold specHost
          simp [Fe.EVM.gas, Fe.EVM.next, hwfeed, xval]
        refine ⟨_, { w with feed := frest },
          .single (stepTo_builtin hat hf hk rfl (by simp) (Fold.scalarArgsP_eq _ false (scalarArgsP_nil P)) hx hv'), rfl, rfl, ?_, ?_⟩
        · refine Inv.setVal hinv (fun j hj => insert_ne (fun he => hz (he ▸ hj)))
            (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_
          · rw [hvz]
            simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
            exact ⟨rfl, (pattern_ofPattern' _ (toNat_lt_pow _)).symm, by decide, Sem.IntTy.ofPattern_fits _ (by simp) _⟩
          · intro j hj; rw [hvz] at hj; cases hj; exact List.mem_cons_self
        · obtain ⟨ha, hl, hrd, -, hca⟩ := hrel.world
          exact hrel.setWorld ⟨ha, hl, hrd, rfl, hca⟩ rfl rfl rfl
      · have hnh : nonHaltBuiltin name = true := by
          cases name <;> simp only [ctxBuiltin?] at hcf <;> try contradiction
          all_goals rfl
        obtain ⟨u, hi', hspec⟩ := stepInst_ctx_noGas (c := c) (I := I) (env := env) (st := hs) hcf hng
        rw [hi'] at hi
        simp only [IRes.ok.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        have henv' := bindVals_one hb
        subst henv'
        let xval : Value := .int ((Sem.IntTy.mk 256 false).ofPattern u.toNat)
        have hx : (((intrinsic P (specHost regionLen creations) (.builtin name) #[] res tyArgs
            #[] : InterpM Env World Value).run s).run).exec I w = some (.ok (.ok (xval, s), w)) := by
          rw [intrinsic_ctx hcf hres, go_bind, Fe.M.exec_bind, go_liftHost, Fe.M.exec_bind]
          simp [hspec hrel.world, xval]
        refine ⟨_, w, .single (stepTo_builtin hat hf hk hnh (by simp) (Fold.scalarArgsP_eq _ false (scalarArgsP_nil P)) hx hv'), rfl, rfl, ?_, hrel⟩
        · refine Inv.setVal hinv (fun j hj => insert_ne (fun he => hz (he ▸ hj)))
            (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_
          · rw [hvz]
            simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
            exact ⟨rfl, (pattern_ofPattern' _ (toNat_lt_pow _)).symm, by decide, Sem.IntTy.ofPattern_fits _ (by simp) _⟩
          · intro j hj; rw [hvz] at hj; cases hj; exact List.mem_cons_self
    · have hnh : nonHaltBuiltin name = true := by
        rcases word1Builtin?_eq hw with
          ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
      obtain ⟨y, hy, hr⟩ := hinv.vals _ _ hcl
      rw [hvo, Option.bind_some] at hr
      obtain ⟨n, rfl, hev⟩ := valRel_word256 hr
      have hpat : (Sem.IntTy.mk 256 sg).pattern n = (n % (wordMod : Int)).toNat := rfl
      have hq : (n % (wordMod : Int)).toNat < 2 ^ 256 := by
        rw [← hpat]; exact Sem.IntTy.pattern_lt ⟨256, sg⟩ n
      rw [hpat] at hev
      obtain ⟨u, hi', hspec⟩ := stepInst_word1 (c := c) (I := I) (st := hs) hw hq hev
      rw [hi'] at hi
      simp only [IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have henv' := bindVals_one hb
      subst henv'
      let xval : Value := .int ((Sem.IntTy.mk 256 false).ofPattern u.toNat)
      have hx : (((intrinsic P (specHost regionLen creations) (.builtin name) #[p] res tyArgs
          #[.int n] : InterpM Env World Value).run s).run).exec I w = some (.ok (.ok (xval, s), w)) := by
        rw [intrinsic_word1 hw ht hres]
        have hm := @hspec regionLen creations w hrel.world
        rcases word1Builtin?_eq hw with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · dsimp only at hm
          have hcd : ((specHost regionLen creations).callDataRead (n % (wordMod : Int)).toNat 32).exec I w =
              some (.ok (I.calldata.readWithPadding (n % (wordMod : Int)).toNat 32, w)) := rfl
          simp only [go_bind, Fe.M.exec_bind, go_liftHost, hcd] at hm ⊢
          have hm' : bytesNat (I.calldata.readWithPadding (n % (wordMod : Int)).toNat 32) % 2 ^ 256 = u.toNat := by
            simpa using hm
          have hu : (Sem.IntTy.mk 256 false).ofPattern (bytesNat (I.calldata.readWithPadding (n % (wordMod : Int)).toNat 32)) =
              (Sem.IntTy.mk 256 false).ofPattern u.toNat := by
            simp only [Sem.IntTy.ofPattern]
            rw [hm', Nat.mod_eq_of_lt (toNat_lt_pow u)]
          simp [xval, hu]
        all_goals
          dsimp only at hm
          simp only [go_bind, Fe.M.exec_bind, go_liftHost, hm, Fe.M.exec_pure]
          rfl
      refine ⟨_, w, .single (stepTo_builtin hat hf hk hnh (mapM_value_one hy) (Fold.scalarArgsP_eq _ false (wordTy?_spec ht).2) hx hv'), rfl, rfl, ?_, hrel⟩
      · refine Inv.setVal hinv (fun j hj => insert_ne (fun he => hz (he ▸ hj)))
          (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_
        · rw [hvz]
          simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
          exact ⟨rfl, (pattern_ofPattern' _ (toNat_lt_pow _)).symm, by decide, Sem.IntTy.ofPattern_fits _ (by simp) _⟩
        · intro j hj; rw [hvz] at hj; cases hj; exact List.mem_cons_self
    · have hnh : nonHaltBuiltin name = true := by
        rcases word3Builtin?_eq hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
      obtain ⟨y0, hy0, hr0⟩ := hinv.vals _ _ hcl0
      obtain ⟨y1, hy1, hr1⟩ := hinv.vals _ _ hcl1
      obtain ⟨y2, hy2, hr2⟩ := hinv.vals _ _ hcl2
      rw [hvo0, Option.bind_some] at hr0
      rw [hvo1, Option.bind_some] at hr1
      rw [hvo2, Option.bind_some] at hr2
      obtain ⟨n0, rfl, hev0⟩ := valRel_word256 hr0
      obtain ⟨n1, rfl, hev1⟩ := valRel_word256 hr1
      obtain ⟨n2, rfl, hev2⟩ := valRel_word256 hr2
      have hq0 : (n0 % (wordMod : Int)).toNat < 2 ^ 256 := Sem.IntTy.pattern_lt ⟨256, sg0⟩ n0
      have hq1 : (n1 % (wordMod : Int)).toNat < 2 ^ 256 := Sem.IntTy.pattern_lt ⟨256, sg1⟩ n1
      have hq2 : (n2 % (wordMod : Int)).toNat < 2 ^ 256 := Sem.IntTy.pattern_lt ⟨256, sg2⟩ n2
      have hp0 : (Sem.IntTy.mk 256 sg0).pattern n0 = (n0 % (wordMod : Int)).toNat := rfl
      have hp1 : (Sem.IntTy.mk 256 sg1).pattern n1 = (n1 % (wordMod : Int)).toNat := rfl
      have hp2 : (Sem.IntTy.mk 256 sg2).pattern n2 = (n2 % (wordMod : Int)).toNat := rfl
      rw [hp0] at hev0
      rw [hp1] at hev1
      rw [hp2] at hev2
      obtain ⟨hu, hi'⟩ := stepInst_word3 (c := c) (I := I) (st := hs) hw hq0 hq1 hq2 hev0 hev1 hev2
      rw [hi'] at hi
      simp only [IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have henv' := bindVals_one hb
      subst henv'
      let q0 := (n0 % (wordMod : Int)).toNat
      let q1 := (n1 % (wordMod : Int)).toNat
      let q2 := (n2 % (wordMod : Int)).toNat
      let u := if q2 = 0 then 0 else if name = .AddMod then (q0 + q1) % q2 else (q0 * q1) % q2
      let xval : Value := .int ((Sem.IntTy.mk 256 false).ofPattern u)
      have ha : (#[x0, x1, x2].mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) =
          pure #[.int n0, .int n1, .int n2] := by
        rw [Array.mapM_eq_mapM_toList]
        simp [Frame.value, hy0, hy1, hy2]
      have hx : (((intrinsic P (specHost regionLen creations) (.builtin name) #[p0, p1, p2] res tyArgs
          #[.int n0, .int n1, .int n2] : InterpM Env World Value).run s).run).exec I w =
          some (.ok (.ok (xval, s), w)) := by
        rw [intrinsic_word3 hw ht0 ht1 ht2 hres]
        rfl
      refine ⟨_, w, .single (stepTo_builtin hat hf hk hnh ha (Fold.scalarArgsP_eq _ false (wordTy?_spec3 ht0 ht1 ht2).2.2.2) hx hv'), rfl, rfl, ?_, hrel⟩
      · refine Inv.setVal hinv (fun j hj => insert_ne (fun he => hz (he ▸ hj)))
          (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_
        · rw [hvz]
          simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
          exact ⟨rfl, (pattern_ofPattern' _ hu).symm, by decide, Sem.IntTy.ofPattern_fits _ (by simp) _⟩
        · intro j hj; rw [hvz] at hj; cases hj; exact List.mem_cons_self
  · have hv' : v < fr.env.size := hinv.envSize ▸ hv
    obtain ⟨y0, hy0, hr0⟩ := hinv.vals _ _ hcl0
    obtain ⟨y1, hy1, hr1⟩ := hinv.vals _ _ hcl1
    rw [hvo0, Option.bind_some] at hr0
    rw [hvo1, Option.bind_some] at hr1
    obtain ⟨n0, rfl, hev0⟩ := valRel_word256 hr0
    obtain ⟨n1, rfl, hev1⟩ := valRel_word256 hr1
    rw [stepInst_sstore_ops hev0 hev1] at hi
    by_cases hperm : I.perm = true
    · simp only [hperm, ite_true, IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have henv' := bindVals_nil hb
      subst henv'
      let q0 := (Sem.IntTy.mk 256 sg0).pattern n0
      let q1 := (Sem.IntTy.mk 256 sg1).pattern n1
      have ha : (#[x0, x1].mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[.int n0, .int n1] := by
        rw [Array.mapM_eq_mapM_toList]
        simp [Frame.value, hy0, hy1]
      have hq0w : (n0 % (wordMod : Int)).toNat = q0 := rfl
      have hq1w : (n1 % (wordMod : Int)).toNat = q1 := rfl
      have hx : (((intrinsic P (specHost regionLen creations) (.builtin .Sstore) #[p0, p1] res tyArgs
          #[.int n0, .int n1] : InterpM Env World Value).run s).run).exec I w =
          some (.ok (.ok (unitValue, s), stored I w q0 q1)) := by
        rw [intrinsic_sstore ht0 ht1, go_bind, Fe.M.exec_bind, go_liftHost, Fe.M.exec_bind]
        simp only [specHost_sstore, exec_sstore, hperm, ite_true, hq0w, hq1w]
        rfl
      refine ⟨_, stored I w q0 q1, .single (stepTo_builtin hat hf hk rfl ha (Fold.scalarArgsP_eq _ false (wordTy?_spec2 ht0 ht1)) hx hv'), rfl, rfl, ?_, ?_⟩
      · refine Inv.setVal hinv (fun _ _ => rfl) (fun _ h => h) hv ?_ ?_
        · rw [hv0]; trivial
        · intro j hj; rw [hv0] at hj; cases hj
      · obtain ⟨ha', hl, hrd, hfd, hc⟩ := hrel.world
        exact hrel.setWorld ⟨by simp only [stored, ha']; rfl, hl, hrd, hfd, hc⟩ rfl rfl rfl
    · simp [hperm] at hi

/-- What a statement carried by one U instruction is (A1, A2, C2's builtins that read the call). -/
theorem stmt1_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs}
    {st : Statement} {i : HStmt} (hok : tmplOk P b r a st [i] = some a') :
    (∃ v pty mode x p k sg, st.kind = .define v (.load ⟨.root k, #[], pty⟩ mode) ∧
      i = ⟨[(x, .int 256)], .base (.evm .sload [.var p])⟩ ∧ int256? P pty = some sg ∧
      valClass P b v = some (.word 256 sg) ∧ v < b.values.size ∧ x ∉ a.dU ∧ r.val v = some (.var x) ∧
      storageRoot P b r k = some p ∧ a' = { a with dN := (v, .word 256 sg) :: a.dN, dU := x :: a.dU }) ∨
    (∃ pty op p o k sg sg', st.kind = .store ⟨.root k, #[], pty⟩ op ∧
      i = ⟨[], .base (.evm .sstore [.var p, o])⟩ ∧ int256? P pty = some sg ∧
      a.cls op.value = some (.word 256 sg') ∧ r.val op.value = some o ∧
      storageRoot P b r k = some p ∧ a' = a) ∨
    (∃ v sp g args effs, st.kind = .define v (.call sp g args effs) ∧ envOk P b r a v g args effs [i] = some a') := by
  obtain ⟨id, kind⟩ := st
  cases kind with
  | «end» a => simp [tmplOk] at hok
  | checkIndex => simp [tmplOk] at hok
  | drop => simp [tmplOk] at hok
  | store place op =>
    obtain ⟨base, path, pty⟩ := place
    simp only [tmplOk, storeOk] at hok
    split at hok
    · next _ p o hi =>
      simp only [List.cons.injEq, and_true] at hi
      subst hi
      split at hok
      · next _ _ _ k sg wbits sg' hsg hcl =>
        split at hok
        · next hc =>
          obtain ⟨rfl, hpath, hvi, hroot⟩ := hc
          cases hok
          simp only [Array.isEmpty_iff] at hpath
          subst hpath
          exact .inr (.inl ⟨pty, op, p, o, k, sg, sg', rfl, rfl, hsg, hcl, valIs_eq hvi, hroot, rfl⟩)
        · cases hok
      · cases hok
    · cases hok
  | define v e =>
    cases e
    all_goals simp only [tmplOk, List.isEmpty_cons, Bool.false_eq_true, ite_false] at hok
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
            exact .inl ⟨v, pty, mode, x, p, k, _, rfl, rfl, hsg, hcl, hv, hx, valIs_eq hvi, hroot, rfl⟩
          · cases hok
        · cases hok
      · cases hok
    case call sp g args effs => exact .inr (.inr ⟨v, sp, g, args, effs, rfl, hok⟩)

/-- The located root `k` of `Inv`'s frame, a whole slot of storage held by the U parameter value `vp`: its slot `ad`,
    held there. -/
theorem Inv.storageRoot {W : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} {k p : Nat} (hinv : Inv W s base P b r fr env a) (hroot : storageRoot P b r k = some p) :
    ∃ info ad, b.roots[k]? = some info ∧ pinnedSpace P info.ty .storage = .storage ∧
      fr.roots[k]? = some (some (.host .storage ad none)) ∧ env[p]? = some (.int 256 ad) := by
  obtain ⟨info, hrk, hbk, hprov, hsp, hpin⟩ := storageRoot_some hroot
  obtain ⟨ref, href, hrr⟩ := hinv.roots.param hbk hrk hprov
  rw [hsp] at hrr
  obtain ⟨ad, rfl, ha⟩ := valRel_stateRef hrr
  exact ⟨info, ad, hbk, hpin, href, ha⟩

/-- A statement carried by one U instruction (A1, A2, C2's builtins that read the call) whose instruction goes on: the statement's spec steps, `Inv`
    and `StRel` kept. -/
theorem stmt1_step {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {W : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env env' : HEnv} {a a' : Abs}
    {blk : Block} {st : Statement} {i : HStmt} {rest : List Frame} {w : World}
    {c : Fe.Sonatina.H.Ctx} {structs : List (String × List Fe.Sonatina.Ty)} {hs hs' : Fe.Sonatina.H.State}
    {vals : List Fe.Sonatina.H.Val}
    (hok : tmplOk P b r a st [i] = some a') (hinv : Inv W s base P b r fr env a)
    (hat : AtStmt fr blk st) (hrel : StRel W s w hs) (hi : stepInst c I env hs i.inst = .ok vals hs')
    (hb : bindVals structs env i.dsts vals = some env') :
    ∃ fr' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w' ∧
      fr'.block = fr.block ∧ fr'.stmt = fr.stmt + 1 ∧ Inv W s base P b r fr' env' a' ∧ StRel W s w' hs' := by
  obtain ⟨id, kind⟩ := st
  rcases stmt1_cases hok with ⟨v, pty, mode, x, p, k, sg, hk, rfl, hsg, hcl, hv, hx, hvx, hroot, rfl⟩ |
    ⟨pty, op, p, o, k, sg, sg', hk, rfl, hsg, hcl, hvo, hroot, rfl⟩ | ⟨v, sp, g, args, effs, hk, henv⟩
  rotate_left 2
  · simp only at hk
    subst hk
    exact env_step henv hinv hat hrel hi hb
  · simp only at hk
    subst hk
    obtain ⟨info, ad, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    obtain ⟨tinfo, ht, hint⟩ := int256?_some hsg
    rw [stepInst_sload ha] at hi
    cases hi
    have henv := bindVals_one hb
    subst henv
    have hacc : w.accounts = hs.world.accounts := hrel.world.1
    refine ⟨_, w, steps_loadRoot P I hat (hinv.body ▸ hbk) hfr hpin ht hint (hinv.envSize ▸ hv), rfl, rfl, ?_,
      hrel⟩
    refine Inv.setVal hinv (fun j hj => ?_) (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_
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
    obtain ⟨info, ad, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    obtain ⟨tinfo, ht, hint⟩ := int256?_some hsg
    obtain ⟨xv, hxv, hr'⟩ := hinv.vals _ _ hcl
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
        hinv.succ, ?_⟩
      obtain ⟨ha', hl, hrd, hfd, hc⟩ := hrel.world
      exact hrel.setWorld ⟨by simp [stored, ha', pattern_signed 256 sg sg'], hl, hrd, hfd, hc⟩ rfl rfl rfl
    · simp [hperm] at hi

/-- A statement carried by one U instruction (A1, A2, C2's builtins that read the call) whose instruction exits: the spec exits so too. -/
theorem stmt1_exit {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {W : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs}
    {blk : Block} {st : Statement} {i : HStmt} {rest : List Frame} {w : World}
    {c : Fe.Sonatina.H.Ctx} {hs : Fe.Sonatina.H.State} {e : Exit World}
    (hok : tmplOk P b r a st [i] = some a') (hinv : Inv W s base P b r fr env a)
    (hat : AtStmt fr blk st) (hi : stepInst c I env hs i.inst = .exit e) :
    ∃ e', (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s' w' ∧
      StepExits P (specHost regionLen creations) I m s' w' e') ∧ ExitRel e e' := by
  obtain ⟨id, kind⟩ := st
  rcases stmt1_cases hok with ⟨v, pty, mode, x, p, k, sg, hk, rfl, hsg, hcl, hv, hx, hvx, hroot, rfl⟩ |
    ⟨pty, op, p, o, k, sg, sg', hk, rfl, hsg, hcl, hvo, hroot, rfl⟩ | ⟨v, sp, g, args, effs, hk, henv⟩
  rotate_left 2
  · simp only at hk; subst hk
    exact env_exit henv hinv hat hi
  · obtain ⟨info, ad, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    rw [stepInst_sload ha] at hi
    cases hi
  · simp only at hk
    subst hk
    obtain ⟨info, ad, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    obtain ⟨tinfo, ht, hint⟩ := int256?_some hsg
    obtain ⟨xv, hxv, hr'⟩ := hinv.vals _ _ hcl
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

/-- A statement carried by one U instruction (A1, A2, C2's builtins that read the call): its instruction is never `ub`. -/
theorem stmt1_noUb {P : Program} {I : ExecutionEnv} {W : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {a a' : Abs} {st : Statement} {i : HStmt} {c : Fe.Sonatina.H.Ctx}
    {hs : Fe.Sonatina.H.State}
    (hok : tmplOk P b r a st [i] = some a') (hinv : Inv W s base P b r fr env a) :
    stepInst c I env hs i.inst ≠ .ub := by
  rcases stmt1_cases hok with ⟨v, pty, mode, x, p, k, sg, hk, rfl, hsg, hcl, hv, hx, hvx, hroot, rfl⟩ |
    ⟨pty, op, p, o, k, sg, sg', hk, rfl, hsg, hcl, hvo, hroot, rfl⟩ | ⟨v, sp, g, args, effs, hk, henv⟩
  rotate_left 2
  · exact env_noUb henv hinv
  · obtain ⟨info, ad, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    rw [stepInst_sload ha]
    simp
  · obtain ⟨info, ad, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    obtain ⟨xv, hxv, hr'⟩ := hinv.vals _ _ hcl
    obtain ⟨n, rfl, hev⟩ := valRel_word256 hr'
    rw [hvo] at hev
    simp only [Option.bind_some] at hev
    rw [stepInst_sstore ha hev]
    split <;> simp

/-- A statement carried by one U instruction (A1, A2, C2's builtins that read the call): an EVM operation, which the relation runs by `stepInst`. -/
theorem stmt1_inst {P : Program} {b : Body} {r : FnRec} {a a' : Abs}
    {st : Statement} {i : HStmt} (hok : tmplOk P b r a st [i] = some a') :
    ∃ eop args, i.inst = .base (.evm eop args) := by
  rcases stmt1_cases hok with ⟨_, _, _, _, p, _, _, _, rfl, _⟩ | ⟨_, _, p, o, _, _, _, _, rfl, _⟩ |
    ⟨_, _, _, _, _, _, henv⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩
  · exact env_inst_shape henv

/-- A statement no U instruction carries (A3, A4, A5, a fold): `Sim`, the cells, the ghost world, the world and the H
    environment unchanged. -/
theorem tmpl0_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {W : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement}
    {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}
    (hok : tmplOk P b r a st [] = some a') (hinv : Inv W s base P b r fr env a) (hat : AtStmt fr blk st)
    (hrel : StRel W s w hs) : Sim P host I base b r rest W s w fr a' 1 (.cont env hs) := by
  obtain ⟨fr', hst, hb, hn, hinv'⟩ := tmpl0_steps (host := host) (I := I) (rest := rest) (w := w) hok hinv hat
  exact ⟨W, s, w, fr', W.le_refl, CellsKeep.refl base s W, hst, hb, hn, hinv', hrel⟩

/-- A statement carried by one U instruction (A1, A2, C2's builtins that read the call): `Sim` of the instruction's run, the cells and the ghost world
    unchanged. -/
theorem tmpl1_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {S : HSection} {W : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {a a' : Abs} {blk : Block} {st : Statement} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : tmplOk P b r a st [i] = some a') (hinv : Inv W s base P b r fr env a) (hat : AtStmt fr blk st)
    (hrel : StRel W s w hs) (hrun : InstRun S I env hs i o) :
    Sim P (specHost regionLen creations) I base b r rest W s w fr a' 1 o := by
  obtain ⟨eop, args, he⟩ := stmt1_inst hok
  cases hrun with
  | step hi hb =>
    obtain ⟨fr', w', hst, hb', hn, hinv', hrel'⟩ := stmt1_step (rest := rest) hok hinv hat hrel hi hb
    exact ⟨W, s, w', fr', W.le_refl, CellsKeep.refl base s W, hst, hb', hn, hinv', hrel'⟩
  | exit hi =>
    obtain ⟨e', hx, hr⟩ := stmt1_exit (rest := rest) (w := w) hok hinv hat hi
    exact ⟨e', hx, ⟨_, rfl, hr⟩⟩
  | ub hi => exact absurd hi (stmt1_noUb hok hinv)
  | alloca hi => rw [he] at hi; cases hi
  | objAlloc hi => rw [he] at hi; cases hi
  | malloc hi => rw [he] at hi; cases hi
  | exhausted hi => rw [he] at hi; cases hi

/-- A statement carried by one U instruction (A1, A2, C2's builtins that read the call): no call. -/
theorem tmpl1_noCall {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement} {i : HStmt}
    (hok : tmplOk P b r a st [i] = some a') (g : String) (ops : List Fe.Sonatina.Operand) :
    i.inst ≠ .base (.call g ops) := by
  obtain ⟨eop, args, he⟩ := stmt1_inst hok
  rw [he]
  intro h
  cases h

/-! ## Soundness of the terminator template -/

/-- A6: the U `return` whose N block is past its statements: the spec frame is at its `return`, of a value related to
    what U returns. -/
theorem term_sound {P : Program} {I : ExecutionEnv} {W : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {a : Abs} {blk : Block} {ht : HTerm} {hs : Fe.Sonatina.H.State}
    {vals : List Fe.Sonatina.H.Val}
    (htok : termOk r a.dN blk.terminator ht = true) (hinv : Inv W s base P b r fr env a)
    (hb : b.blocks[fr.block]? = some blk) (hend : blk.statements[fr.stmt]? = none)
    (h : stepTerm I env hs ht = .ret vals) :
    ∃ v, AtReturn fr v ∧ ValRel W s r.ret v vals.head? := by
  have hb' : fr.body.blocks[fr.block]? = some blk := hinv.body ▸ hb
  have hat := fun {ret : Option Operand} {v : Value} (ht' : blk.terminator = .return ret) (hv : RetVal fr ret v) =>
    atReturn_of (hinv.body ▸ hinv.flags) hb' hend ht' hinv.work hinv.sessions hinv.borrows hv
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
    simp only [Bool.and_eq_true, beq_iff_eq] at htok
    obtain ⟨hcl, hops⟩ := htok
    obtain ⟨x, hx, hr⟩ := hinv.vals _ _ hcl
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

end Fe.Link2
