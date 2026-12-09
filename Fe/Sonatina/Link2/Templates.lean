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
- A6 `return` / `return v` against U's `return` / `return ρ(v)` (`termOk`).

The class of each value a template defines goes in the checker's state (`Abs.cls`, tip T4c4): its type's (`valClass`)
for A1, A4, A5 and folds, `src`'s for A3 (which must be `v`'s type's); a template reads an operand's class there.

A7, the entry, is `Link2/FuncSim.lean`'s (`enter`).

Soundness (`tmpl0_sound`, `tmpl1_sound`, `term_sound`): from a spec frame and an H environment related by `Inv`
(`Link2/Inv.lean`), the range's H run gives the statement's spec steps with `Inv` and `StRel` kept, or an exit the spec
makes too (`static`, for a store in a static call); never `ub` (`Sim`).  The checker's statement kinds are these, the
calls' (`Link2/FuncSim.lean`) and the slot templates' (`Link2/Slots.lean`), one dispatcher over them (`stmtOk`).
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
def loadOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) : List HStmt → Option Abs
  | [⟨[(x, .int bits)], .base (.evm .sload [.var p])⟩] =>
    match place.base, int256? P place.ty, valClass P b v with
    | .root k, some sg, some (.word wbits sg') =>
      if bits = 256 ∧ wbits = 256 ∧ sg' = sg ∧ place.path.isEmpty = true ∧ v < b.values.size ∧ x ∉ a.dU ∧
          valIs r v (some (.var x)) = true ∧ storageRoot P b r k = some p then
        some ⟨(v, .word wbits sg') :: a.dN, x :: a.dU, a.slots⟩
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
    if v < b.values.size ∧ valClass P b v = some c ∧ valEq r v op.value = true then some ⟨(v, c) :: a.dN, a.dU, a.slots⟩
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
    if v < b.values.size ∧ constRel P b r v cv = true then some ⟨(v, cl) :: a.dN, a.dU, a.slots⟩ else none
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
    if v < b.values.size ∧ heldAs r v c x = true then some ⟨(v, c) :: a.dN, a.dU, a.slots⟩ else none
  | _, _ => none

/-- A1–A5 and folds: the statement `st` against the U instructions `seg` that carry it, from the checker's state `a`
    before it: the state after it, if a template accepts the pair. -/
def tmplOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (st : Statement) (seg : List HStmt) : Option Abs :=
  match st.kind with
  | .define v (.load place _) => loadOk P b r a v place seg
  | .store place op => storeOk P b r a place op seg
  | .define v (.forward op) => if seg.isEmpty then forwardOk P b r a v op else none
  | .define v (.const c) => if seg.isEmpty then constOk P b r a v c else none
  | .define v e => if seg.isEmpty then foldOk P b r a v e else none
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
  | checkIndex => simp [tmplOk] at hok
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
    all_goals exact stmt0_fold hok hinv hat

/-- What a statement carried by one U instruction is (A1, A2). -/
theorem stmt1_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs}
    {st : Statement} {i : HStmt} (hok : tmplOk P b r a st [i] = some a') :
    (∃ v pty mode x p k sg, st.kind = .define v (.load ⟨.root k, #[], pty⟩ mode) ∧
      i = ⟨[(x, .int 256)], .base (.evm .sload [.var p])⟩ ∧ int256? P pty = some sg ∧
      valClass P b v = some (.word 256 sg) ∧ v < b.values.size ∧ x ∉ a.dU ∧ r.val v = some (.var x) ∧
      storageRoot P b r k = some p ∧ a' = ⟨(v, .word 256 sg) :: a.dN, x :: a.dU, a.slots⟩) ∨
    (∃ pty op p o k sg sg', st.kind = .store ⟨.root k, #[], pty⟩ op ∧
      i = ⟨[], .base (.evm .sstore [.var p, o])⟩ ∧ int256? P pty = some sg ∧
      a.cls op.value = some (.word 256 sg') ∧ r.val op.value = some o ∧
      storageRoot P b r k = some p ∧ a' = a) := by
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
          exact .inr ⟨pty, op, p, o, k, sg, sg', rfl, rfl, hsg, hcl, valIs_eq hvi, hroot, rfl⟩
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

/-- The located root `k` of `Inv`'s frame, a whole slot of storage held by the U parameter value `vp`: its slot `ad`,
    held there. -/
theorem Inv.storageRoot {W : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} {k p : Nat} (hinv : Inv W s base P b r fr env a) (hroot : storageRoot P b r k = some p) :
    ∃ info ad, b.roots[k]? = some info ∧ pinnedSpace P info.ty .storage = .storage ∧
      fr.roots[k]? = some (some (.host .storage ad none)) ∧ env[p]? = some (.int 256 ad) := by
  obtain ⟨info, hrk, hbk, hsp, hpin⟩ := storageRoot_some hroot
  obtain ⟨ref, href, hrr⟩ := hinv.roots.param hbk hrk
  rw [hsp] at hrr
  obtain ⟨ad, rfl, ha⟩ := valRel_stateRef hrr
  exact ⟨info, ad, hbk, hpin, href, ha⟩

/-- A statement carried by one U instruction (A1, A2) whose instruction goes on: the statement's spec steps, `Inv`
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
    ⟨pty, op, p, o, k, sg, sg', hk, rfl, hsg, hcl, hvo, hroot, rfl⟩
  · simp only at hk
    subst hk
    obtain ⟨info, ad, hbk, hpin, hfr, ha⟩ := hinv.storageRoot hroot
    obtain ⟨tinfo, ht, hint⟩ := int256?_some hsg
    rw [stepInst_sload ha] at hi
    cases hi
    have henv := bindVals_one hb
    subst henv
    have hacc : w.accounts = hs.world.accounts := hrel.1.1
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
        hinv.succ, ?_, hrel.2⟩
      obtain ⟨ha', hl, hrd, hfd, hc⟩ := hrel.1
      exact ⟨by simp [stored, ha', pattern_signed 256 sg sg'], hl, hrd, hfd, hc⟩
    · simp [hperm] at hi

/-- A statement carried by one U instruction (A1, A2) whose instruction exits: the spec exits so too. -/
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
    ⟨pty, op, p, o, k, sg, sg', hk, rfl, hsg, hcl, hvo, hroot, rfl⟩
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

/-- A statement carried by one U instruction (A1, A2): its instruction is never `ub`. -/
theorem stmt1_noUb {P : Program} {I : ExecutionEnv} {W : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {a a' : Abs} {st : Statement} {i : HStmt} {c : Fe.Sonatina.H.Ctx}
    {hs : Fe.Sonatina.H.State}
    (hok : tmplOk P b r a st [i] = some a') (hinv : Inv W s base P b r fr env a) :
    stepInst c I env hs i.inst ≠ .ub := by
  rcases stmt1_cases hok with ⟨v, pty, mode, x, p, k, sg, hk, rfl, hsg, hcl, hv, hx, hvx, hroot, rfl⟩ |
    ⟨pty, op, p, o, k, sg, sg', hk, rfl, hsg, hcl, hvo, hroot, rfl⟩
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

/-- A statement carried by one U instruction (A1, A2): an EVM operation, which the relation runs by `stepInst`. -/
theorem stmt1_inst {P : Program} {b : Body} {r : FnRec} {a a' : Abs}
    {st : Statement} {i : HStmt} (hok : tmplOk P b r a st [i] = some a') :
    ∃ eop args, i.inst = .base (.evm eop args) := by
  rcases stmt1_cases hok with ⟨_, _, _, _, p, _, _, _, rfl, _⟩ | ⟨_, _, p, o, _, _, _, _, rfl, _⟩
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- A statement no U instruction carries (A3, A4, A5, a fold): `Sim`, the cells, the ghost world, the world and the H
    environment unchanged. -/
theorem tmpl0_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {W : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement}
    {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}
    (hok : tmplOk P b r a st [] = some a') (hinv : Inv W s base P b r fr env a) (hat : AtStmt fr blk st)
    (hrel : StRel W s w hs) : Sim P host I base b r rest W s w fr a' 1 (.cont env hs) := by
  obtain ⟨fr', hst, hb, hn, hinv'⟩ := tmpl0_steps (host := host) (I := I) (rest := rest) (w := w) hok hinv hat
  exact ⟨W, s, w, fr', W.le_refl, CellsKeep.refl base s, hst, hb, hn, hinv', hrel⟩

/-- A statement carried by one U instruction (A1, A2): `Sim` of the instruction's run, the cells and the ghost world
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
    exact ⟨W, s, w', fr', W.le_refl, CellsKeep.refl base s, hst, hb', hn, hinv', hrel'⟩
  | exit hi =>
    obtain ⟨e', hx, hr⟩ := stmt1_exit (rest := rest) (w := w) hok hinv hat hi
    exact ⟨e', hx, ⟨_, rfl, hr⟩⟩
  | ub hi => exact absurd hi (stmt1_noUb hok hinv)
  | alloca hi => rw [he] at hi; cases hi
  | objAlloc hi => rw [he] at hi; cases hi
  | malloc hi => rw [he] at hi; cases hi
  | exhausted hi => rw [he] at hi; cases hi

/-- A statement carried by one U instruction (A1, A2): no call. -/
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

/-- A6: a U `return` neither jumps nor halts. -/
theorem term_ret_only {I : ExecutionEnv} {r : FnRec} {dN : List (ValueId × Class)} {t : Terminator} {ht : HTerm}
    {env : HEnv} {hs : Fe.Sonatina.H.State} (htok : termOk r dN t ht = true) :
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
