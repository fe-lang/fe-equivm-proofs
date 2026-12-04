import Fe.Sonatina.Stage3.Steps.LsrVal
import Fe.Sonatina.Stage3.Steps.LicmHoist

/-!
# Addresses read off their definitions (`s3/loops`, `loop_strength_reduce`)

`addrSpec c X` is a `DefFacts.DefSpec`: the statements that compute an address from a base and an induction variable (`gep` of a
variable base with the indices `0` and an integer variable of `X`, `bitcast` to a pointer type, `ptr_to_int` to `i256`, `add` and
`sub` with an integer second operand, `mul` of two integers), each with the value it gives as a function of the environment at its
operands alone (`valInst`).  Its side invariant is `IntVars X`: an operand that must be an integer is one, so the word of an operand
that is read is its number, whatever the state.

The checker reads an address term back to `base + c + a * iv` (`affP`, with `affI` for the integer terms): the term is a statement of
the function the spec supports, down to the base and the induction variable, and the coefficients are computed from the immediates and
the strides.  `affP_sound`: at a point where the spec's definition fact holds, `base` holds `vb` and `iv` holds an integer `n`, the
term holds `addrF vb (c + a * n)`.
-/

namespace Fe.Sonatina.Stage3.Place.LsrSpec

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Cfg.IntVars (IntVars opOk intVarsOk opOk_int)
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.LsrVal
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.LicmHoist (locate)
open Fe.Sonatina.Stage3.Place.MemLeg

/-! ## The spec -/

/-- The instructions the spec speaks of. -/
def suppInst (structs : List (String × List Ty)) (X : List Nat) : HInst → Bool
  | .gep (.ptr τ) (.var _b) [.imm 256 0, .var y] => X.contains y && (gepStride structs τ).isSome
  | .base (.cast .bitcast (.var _a) (.ptr _t)) => true
  | .base (.cast .ptrToInt (.var _a) (.int 256)) => true
  | .base (.bin .add _a b) => opOk X b
  | .base (.bin .sub _a b) => opOk X b
  | .base (.bin .mul a b) => opOk X a && opOk X b
  | _ => false

/-- The value an instruction of the spec gives at an environment: it reads the environment at the operands only. -/
def valInst (structs : List (String × List Ty)) (e : HEnv) : HInst → Option H.Val
  | .gep (.ptr τ) (.var b) [.imm 256 0, .var y] =>
    match e[b]?, e[y]? with
    | some vb, some vy => gepV structs τ vb vy
    | _, _ => none
  | .base (.cast op (.var a) ty) => (e[a]?).bind (castV op ty)
  | .base (.bin op a b) =>
    match H.evalOp e a, H.evalOp e b with
    | some x, some y => arithV op x y
    | _, _ => none
  | _ => none

theorem suppInst_cases {structs : List (String × List Ty)} {X : List Nat} {i : HInst} (h : suppInst structs X i = true) :
    (∃ τ b y, i = .gep (.ptr τ) (.var b) [.imm 256 0, .var y] ∧ X.contains y = true ∧ (gepStride structs τ).isSome = true) ∨
    (∃ a t, i = .base (.cast .bitcast (.var a) (.ptr t))) ∨
    (∃ a, i = .base (.cast .ptrToInt (.var a) (.int 256))) ∨
    (∃ a b, i = .base (.bin .add a b) ∧ opOk X b = true) ∨
    (∃ a b, i = .base (.bin .sub a b) ∧ opOk X b = true) ∨
    (∃ a b, i = .base (.bin .mul a b) ∧ opOk X a = true ∧ opOk X b = true) := by
  unfold suppInst at h
  split at h
  · next τ b y => simp only [Bool.and_eq_true] at h; exact .inl ⟨τ, b, y, rfl, h.1, h.2⟩
  · next a t => exact .inr (.inl ⟨a, t, rfl⟩)
  · next a => exact .inr (.inr (.inl ⟨a, rfl⟩))
  · next a b => exact .inr (.inr (.inr (.inl ⟨a, b, rfl, h⟩)))
  · next a b => exact .inr (.inr (.inr (.inr (.inl ⟨a, b, rfl, h⟩))))
  · next a b => simp only [Bool.and_eq_true] at h; exact .inr (.inr (.inr (.inr (.inr ⟨a, b, rfl, h.1, h.2⟩))))
  · cases h


/-! ## The spec as a `DefSpec` -/

/-- The statements of the spec: one result, an instruction of `suppInst`. -/
def suppStmt (structs : List (String × List Ty)) (X : List Nat) (s : HStmt) : Bool :=
  match s.dsts with
  | [_] => suppInst structs X s.inst
  | _ => false

theorem suppStmt_spec {structs : List (String × List Ty)} {X : List Nat} {s : HStmt} (h : suppStmt structs X s = true) :
    (∃ t ty, s.dsts = [(t, ty)]) ∧ suppInst structs X s.inst = true := by
  unfold suppStmt at h
  split at h
  · next d hd =>
    obtain ⟨t, ty⟩ := d
    exact ⟨⟨t, ty, hd⟩, h⟩
  · cases h

theorem stepInst_cast_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {cop : CastOp} {a : Nat} {ty : Ty}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.cast cop (.var a) ty)) = .ok vals st') :
    ∃ x v, e[a]? = some x ∧ H.castVal st cop x ty = some v ∧ vals = [v] := by
  cases hx : e[a]? with
  | none => simp [H.stepInst, H.evalOp, hx] at h
  | some x =>
    cases hsc : x.isScalar
    · simp [H.stepInst, H.evalOp, hx, hsc] at h
    · cases hv : H.castVal st cop x ty with
      | none => simp [H.stepInst, H.evalOp, hx, hsc, hv] at h
      | some v =>
        simp [H.stepInst, H.evalOp, hx, hsc, hv] at h
        exact ⟨x, v, rfl, hv, h.1.symm⟩

theorem stepInst_bin_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {op : BinOp} {a b : Operand}
    {vals : List H.Val} (h : H.stepInst c I e st (.base (.bin op a b)) = .ok vals st') :
    ∃ x y v, H.evalOp e a = some x ∧ H.evalOp e b = some y ∧ H.binVal st op x y = some v ∧ vals = [v] := by
  cases hx : H.evalOp e a with
  | none => simp [H.stepInst, hx] at h
  | some x =>
    cases hsx : x.isScalar
    · simp [H.stepInst, hx, hsx] at h
    · cases hy : H.evalOp e b with
      | none => simp [H.stepInst, hx, hsx, hy] at h
      | some y =>
        cases hsy : y.isScalar
        · simp [H.stepInst, hx, hsx, hy, hsy] at h
        · cases hv : H.binVal st op x y with
          | none => simp [H.stepInst, hx, hsx, hy, hsy, hv] at h
          | some v =>
            simp [H.stepInst, hx, hsx, hy, hsy, hv] at h
            exact ⟨x, y, v, rfl, rfl, hv, h.1.symm⟩

/-- A supported statement that gives values gives `valInst`, when the variables of `X` are integers. -/
theorem valInst_run {c : H.Ctx} {I : ExecutionEnv} {X : List Nat} {e : HEnv} {st st' : H.State} {i : HInst} {vals : List H.Val}
    (hs : suppInst c.structs X i = true) (hX : IntVars X e) (hi : H.stepInst c I e st i = .ok vals st') :
    ∃ w, valInst c.structs e i = some w ∧ vals = [w] := by
  rcases suppInst_cases hs with ⟨τ, b, y, rfl, hy, hsz⟩ | ⟨a, t, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl, hb⟩ | ⟨a, b, rfl, hb⟩ |
    ⟨a, b, rfl, ha, hb⟩
  · -- gep
    obtain ⟨sz, hsz'⟩ := Option.isSome_iff_exists.mp hsz
    cases hvb : e[b]? with
    | none => simp [H.stepInst, H.evalOp, hvb] at hi
    | some vb =>
      cases hvy : e[y]? with
      | none => simp [H.stepInst, H.evalOp, hvy] at hi
      | some vy =>
        obtain ⟨m, rfl⟩ := hX y (by simpa using hy) vy hvy
        have hoff := gepOffset_stride hsz' st.word (fun _ _ => rfl) 256 m
        cases vb with
        | ptr blk o =>
          simp [H.stepInst, H.evalOp, hvb, hvy, hoff, H.Val.isScalar] at hi
          refine ⟨.ptr blk ((o + m * sz) % 2 ^ 256), by simp [valInst, hvb, hvy, gepV, hsz'], ?_⟩
          exact hi.1.symm
        | int w n =>
          simp [H.stepInst, H.evalOp, hvb, hvy, hoff, H.Val.isScalar] at hi
          refine ⟨.int 256 ((n + m * sz) % 2 ^ 256), by simp [valInst, hvb, hvy, gepV, hsz'], ?_⟩
          exact hi.1.symm
        | agg _ => simp [H.stepInst, H.evalOp, hvb, hvy, H.Val.isScalar] at hi
        | cref _ _ _ => simp [H.stepInst, H.evalOp, hvb, hvy, H.Val.isScalar] at hi
  · obtain ⟨x, v, hx, hc, rfl⟩ := stepInst_cast_ok hi
    rw [castVal_castV st (.inl ⟨rfl, t, rfl⟩)] at hc
    exact ⟨v, by simp [valInst, hx, hc], rfl⟩
  · obtain ⟨x, v, hx, hc, rfl⟩ := stepInst_cast_ok hi
    rw [castVal_castV st (.inr ⟨rfl, rfl⟩)] at hc
    exact ⟨v, by simp [valInst, hx, hc], rfl⟩
  · obtain ⟨x, y, v, hxa, hyb, hv, rfl⟩ := stepInst_bin_ok hi
    obtain ⟨n, rfl⟩ := opOk_int hX hb hyb
    rw [binVal_arithV st (.inl rfl) ⟨256, n, rfl⟩ (fun h => by cases h)] at hv
    exact ⟨v, by simp [valInst, hxa, hyb, hv], rfl⟩
  · obtain ⟨x, y, v, hxa, hyb, hv, rfl⟩ := stepInst_bin_ok hi
    obtain ⟨n, rfl⟩ := opOk_int hX hb hyb
    rw [binVal_arithV st (.inr (.inl rfl)) ⟨256, n, rfl⟩ (fun h => by cases h)] at hv
    exact ⟨v, by simp [valInst, hxa, hyb, hv], rfl⟩
  · obtain ⟨x, y, v, hxa, hyb, hv, rfl⟩ := stepInst_bin_ok hi
    obtain ⟨n, rfl⟩ := opOk_int hX hb hyb
    obtain ⟨n₁, rfl⟩ := opOk_int hX ha hxa
    rw [binVal_arithV st (.inr (.inr rfl)) ⟨256, n, rfl⟩ (fun _ => ⟨256, n₁, rfl⟩)] at hv
    exact ⟨v, by simp [valInst, hxa, hyb, hv], rfl⟩

/-- The definitions of the address statements: each gives `valInst`, which reads the environment at its operands only. -/
def addrSpec (c : H.Ctx) (X : List Nat) : DefSpec c where
  supp s := suppStmt c.structs X s
  val s e _ := valInst c.structs e s.inst
  Q e := IntVars X e
  single {s} h := (suppStmt_spec h).1
  run {I e st st' s vals} h hQ hs := by
    have hc := (suppStmt_spec h).2
    cases hs with
    | ok hi => exact valInst_run hc hQ hi
    | alloca hs' => rw [hs'] at hc; simp [suppInst] at hc
    | objAlloc hs' => rw [hs'] at hc; simp [suppInst] at hc
    | malloc hs' => rw [hs'] at hc; simp [suppInst] at hc
  agree {s e e' _} h hn := by
    obtain ⟨-, hc⟩ := suppStmt_spec h
    have hev : ∀ o ∈ s.inst.ops, H.evalOp e' o = H.evalOp e o := fun o ho => by
      cases o with
      | var x => exact hn _ ho x (by simp [Operand.ids])
      | imm _ _ => rfl
    show valInst c.structs e' s.inst = valInst c.structs e s.inst
    rcases suppInst_cases hc with ⟨τ, b, y, hi, -, -⟩ | ⟨a, t, hi⟩ | ⟨a, hi⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -, -⟩
    · have h1 := hev (.var b) (by rw [hi]; simp [HInst.ops])
      have h2 := hev (.var y) (by rw [hi]; simp [HInst.ops])
      simp only [H.evalOp] at h1 h2
      rw [hi]; simp only [valInst, h1, h2]
    · have h1 := hev (.var a) (by rw [hi]; simp [HInst.ops, Inst.args])
      simp only [H.evalOp] at h1
      rw [hi]; simp only [valInst, h1]
    · have h1 := hev (.var a) (by rw [hi]; simp [HInst.ops, Inst.args])
      simp only [H.evalOp] at h1
      rw [hi]; simp only [valInst, h1]
    all_goals
      have h1 := hev a (by rw [hi]; simp [HInst.ops, Inst.args])
      have h2 := hev b (by rw [hi]; simp [HInst.ops, Inst.args])
      rw [hi]; simp only [valInst, h1, h2]
  stab _ _ _ := rfl


/-! ## Reading an address term -/

/-- Where the statement of `g` that defines `x` alone is, and its instruction. -/
def defLoc (g : HFunc) (x : Nat) : Option (Nat × Nat × HInst) :=
  match locate g x with
  | some (b, k, ⟨[_], i⟩) => some (b, k, i)
  | _ => none

/-- The instruction of the statement of `g` that defines `x` alone. -/
def defInst (g : HFunc) (x : Nat) : Option HInst := (defLoc g x).map (·.2.2)

/-- The reading of an integer statement from the readings of its operands (`rec`): `(c, a)` with the value `c + a * n`. -/
def affIStep (X : List Nat) (rec : Operand → Option (Nat × Nat)) : HInst → Option (Nat × Nat)
  | .base (.bin .add a b) =>
    if opOk X b then
      match rec a, rec b with
      | some (c₁, a₁), some (c₂, a₂) => some (c₁ + c₂, a₁ + a₂)
      | _, _ => none
    else none
  | .base (.bin .sub a b) =>
    if opOk X b then
      match rec a, rec b with
      | some (c₁, a₁), some (c₂, a₂) => some (c₁ + (2 ^ 256 - c₂ % 2 ^ 256), a₁ + (2 ^ 256 - a₂ % 2 ^ 256))
      | _, _ => none
    else none
  | .base (.bin .mul a b) =>
    if opOk X a && opOk X b then
      match rec a, rec b with
      | some (c₁, a₁), some (c₂, 0) => some (c₁ * c₂, a₁ * c₂)
      | _, _ => none
    else none
  | _ => none

/-- An integer term: `(c, a)` with the value `c + a * n` for the induction variable's value `n`.  The leaves are `i256`
    immediates and `iv`; `add`, `sub` and `mul` by a constant over variables of `X`. -/
def affI (g : HFunc) (X : List Nat) (iv : Option Nat) : Nat → Operand → Option (Nat × Nat)
  | _, .imm bits k => if bits = 256 then some (k, 0) else none
  | 0, .var _ => none
  | fuel + 1, .var x => if iv = some x then some (0, 1) else (defInst g x).bind (affIStep X (affI g X iv fuel))

/-- The reading of an address statement from the readings of its operands (`recP` for an address, `recI` for an integer). -/
def affPStep (structs : List (String × List Ty)) (X : List Nat) (base : Nat) (recP recI : Operand → Option (Nat × Nat)) :
    HInst → Option (Nat × Nat)
  | .gep (.ptr τ) (.var b) [.imm 256 0, .var y] =>
    if b = base && X.contains y then
      match gepStride structs τ, recI (.var y) with
      | some sz, some (c₁, a₁) => some (c₁ * sz, a₁ * sz)
      | _, _ => none
    else none
  | .base (.cast .bitcast (.var a) (.ptr _)) => recP (.var a)
  | .base (.cast .ptrToInt (.var a) (.int 256)) => recP (.var a)
  | .base (.bin .add a b) =>
    if opOk X b then
      match recP a, recI b with
      | some (c₁, a₁), some (c₂, a₂) => some (c₁ + c₂, a₁ + a₂)
      | _, _ => none
    else none
  | .base (.bin .sub a b) =>
    if opOk X b then
      match recP a, recI b with
      | some (c₁, a₁), some (c₂, a₂) => some (c₁ + (2 ^ 256 - c₂ % 2 ^ 256), a₁ + (2 ^ 256 - a₂ % 2 ^ 256))
      | _, _ => none
    else none
  | _ => none

/-- An address term: `(c, a)` with the value `addrF vb (c + a * n)` for the base's value `vb` and the induction variable's value
    `n`.  The leaf is `base`; `gep` into it, `bitcast` and `ptr_to_int`, `add` and `sub` of an integer term. -/
def affP (structs : List (String × List Ty)) (g : HFunc) (X : List Nat) (base : Nat) (iv : Option Nat) :
    Nat → Operand → Option (Nat × Nat)
  | 0, _ => none
  | _, .imm _ _ => none
  | fuel + 1, .var x =>
    if x = base then some (0, 0)
    else (defInst g x).bind (affPStep structs X base (affP structs g X base iv fuel) (affI g X iv fuel))

/-- The reading of a term holds at an environment: the value of the operand is an integer congruent to `c + a * n`. -/
def IdxAff (e : HEnv) (n : Nat) (o : Operand) (c a : Nat) : Prop :=
  ∃ m, H.evalOp e o = some (.int 256 m) ∧ m % 2 ^ 256 = (c + a * n) % 2 ^ 256

/-- The value of the operand is the address `c + a * n` from `vb`. -/
def PtrAff (e : HEnv) (vb : H.Val) (n : Nat) (o : Operand) (c a : Nat) : Prop :=
  H.evalOp e o = some (addrF vb (c + a * n))


/-! ## The reading is sound -/

theorem locate_spec {g : HFunc} (hP : hPre g = true) {w ba ka : Nat} {s : HStmt} (h : locate g w = some (ba, ka, s)) :
    ∃ blk, g.block? ba = some blk ∧ blk.body[ka]? = some s ∧ ∃ d ∈ s.dsts, d.1 = w := by
  unfold locate at h
  obtain ⟨b, hb, h2⟩ := List.exists_of_findSome?_eq_some h
  cases hq : b.body.zipIdx.find? (fun q => q.1.dsts.any (·.1 == w)) with
  | none => simp [hq] at h2
  | some q =>
    simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl, rfl⟩ := h2
    have hmem := List.mem_of_find?_eq_some hq
    have hpred := List.find?_some hq
    obtain ⟨d, hd, hdw⟩ := List.any_eq_true.mp hpred
    exact ⟨b, hblock?_of_mem hP hb, List.mem_zipIdx_iff_getElem?.mp hmem, d, hd, by simpa using hdw⟩

theorem defLoc_spec {g : HFunc} (hP : hPre g = true) {x ba ka : Nat} {i : HInst} (h : defLoc g x = some (ba, ka, i)) :
    ∃ (blk : HBlock) (s : HStmt) (ty : Ty), g.block? ba = some blk ∧ blk.body[ka]? = some s ∧ s.dsts = [(x, ty)] ∧
      s.inst = i := by
  unfold defLoc at h
  rcases hl : locate g x with _ | ⟨ba', ka', s⟩
  · simp [hl] at h
  · obtain ⟨blk, hb, hs, d', hd', hdx⟩ := locate_spec hP hl
    obtain ⟨dsts, i'⟩ := s
    rcases dsts with _ | ⟨d, _ | ⟨d₂, rest⟩⟩
    · simp [hl] at h
    · simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.mem_singleton] at hd'
      subst hd'
      obtain ⟨x', ty⟩ := d'
      simp only at hdx
      subst hdx
      exact ⟨blk, _, ty, hb, hs, rfl, rfl⟩
    · simp [hl] at h

theorem defInst_spec {g : HFunc} (hP : hPre g = true) {x : Nat} {i : HInst} (h : defInst g x = some i) :
    ∃ (ba ka : Nat) (blk : HBlock) (s : HStmt) (ty : Ty), g.block? ba = some blk ∧ blk.body[ka]? = some s ∧
      s.dsts = [(x, ty)] ∧ s.inst = i := by
  obtain ⟨⟨ba, ka, i'⟩, hl, hi⟩ := Option.map_eq_some_iff.mp h
  simp only at hi
  subst hi
  obtain ⟨blk, s, ty, h1, h2, h3, h4⟩ := defLoc_spec hP hl
  exact ⟨ba, ka, blk, s, ty, h1, h2, h3, h4⟩

section sound

variable {c : H.Ctx} {g : HFunc} {X : List Nat} {b k : Nat} {e : HEnv} {iv : Option Nat} {n : Nat}

/-- What a reading needs of the point `(b, k)` of `g` and the environment `e`: strict SSA and a root above `b`, the spec's
    definition fact, the variables of `X` integers, and the induction variable (if the reading has one) holding `n`. -/
structure Pt (c : H.Ctx) (g : HFunc) (X : List Nat) (b k : Nat) (e : HEnv) (iv : Option Nat) (n : Nat) : Prop where
  hP : hPre g = true
  hroot : ∃ e₀, g.dom.idom.find? e₀ = none ∧ g.dom.Anc e₀ b
  hd : ∃ st, DefPoint (addrSpec c X) g b k e st
  hX : IntVars X e
  hiv : ∀ i, iv = some i → e[i]? = some (.int 256 n)

/-- A variable in scope that a supported statement defines: its operands are in scope, and it holds the statement's value. -/
theorem Pt.def_at (pt : Pt c g X b k e iv n) {x : Nat} (hx : DomAt g.skel g.dom b k x) {i : HInst}
    (hdi : defInst g x = some i) (hs : suppInst c.structs X i = true) :
    (∀ y, Operand.var y ∈ i.ops → DomAt g.skel g.dom b k y) ∧ ∃ w, e[x]? = some w ∧ valInst c.structs e i = some w := by
  obtain ⟨ba, ka, blk, s, ty, hbl, hsl, hdst, rfl⟩ := defInst_spec pt.hP hdi
  have hsupp : (addrSpec c X).supp s = true := by simp [addrSpec, suppStmt, hdst, hs]
  obtain ⟨st, hd⟩ := pt.hd
  obtain ⟨hopd, w, hw, hv⟩ := hd ba ka blk s hbl hsl hsupp x (by simp [hdst]) hx
  obtain ⟨e₀, hroot, hre⟩ := pt.hroot
  have hSa : StmtAt g.skel ba ka x := stmtAt_of_hblock hbl hsl (by simp [hdst])
  exact ⟨fun y hy => AliasGen.domAt_after (uniqueDefs_of pt.hP) hroot hre hSa hx (.inr (hopd _ hy y rfl)), w, hw, hv⟩

theorem valInst_bin {structs : List (String × List Ty)} {e : HEnv} {op : BinOp} {a b : Operand} {w : H.Val}
    (h : valInst structs e (.base (.bin op a b)) = some w) :
    ∃ x y, H.evalOp e a = some x ∧ H.evalOp e b = some y ∧ arithV op x y = some w := by
  simp only [valInst] at h
  cases hx : H.evalOp e a <;> cases hy : H.evalOp e b <;> simp_all

theorem arithV_int_cases {op : BinOp} {m₁ m₂ : Nat} {w : H.Val} (h : arithV op (.int 256 m₁) (.int 256 m₂) = some w) :
    w = .int 256 (op.eval 256 m₁ m₂) := by
  simp [arithV] at h
  exact h.symm

/-- A reading of an integer statement is a statement of the spec, and its value is `c₀ + a₀ * n` when its operands are in scope and
    read as their own readings say. -/
theorem affIStep_sound (pt : Pt c g X b k e iv n) {rec : Operand → Option (Nat × Nat)}
    (hrec : ∀ (o : Operand) (c₀ a₀ : Nat), rec o = some (c₀, a₀) →
      (∀ x, o = .var x → DomAt g.skel g.dom b k x) → IdxAff e n o c₀ a₀)
    {i : HInst} {c₀ a₀ : Nat} (h : affIStep X rec i = some (c₀, a₀)) :
    suppInst c.structs X i = true ∧ ((∀ y, Operand.var y ∈ i.ops → DomAt g.skel g.dom b k y) →
      ∃ m, valInst c.structs e i = some (.int 256 m) ∧ m % 2 ^ 256 = (c₀ + a₀ * n) % 2 ^ 256) := by
  unfold affIStep at h
  split at h
  · -- add
    next a b =>
    split at h
    · next hb =>
      split at h
      · next c₁ a₁ c₂ a₂ h1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp [suppInst, hb], fun hops => ?_⟩
        obtain ⟨m₁, hm₁, hc₁⟩ := hrec a c₁ a₁ h1 (fun y hy => hops y (by simp [HInst.ops, Inst.args, hy]))
        obtain ⟨m₂, hm₂, hc₂⟩ := hrec b c₂ a₂ h2 (fun y hy => hops y (by simp [HInst.ops, Inst.args, hy]))
        refine ⟨BinOp.add.eval 256 m₁ m₂, by simp [valInst, hm₁, hm₂, arithV], cg_iff.mpr ?_⟩
        rw [eval_add_z]
        have e1 := cg_iff.mp hc₁
        have e2 := cg_iff.mp hc₂
        push_cast at e1 e2 ⊢
        rw [e1, e2]; ring
      · cases h
    · cases h
  · -- sub
    next a b =>
    split at h
    · next hb =>
      split at h
      · next c₁ a₁ c₂ a₂ h1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp [suppInst, hb], fun hops => ?_⟩
        obtain ⟨m₁, hm₁, hc₁⟩ := hrec a c₁ a₁ h1 (fun y hy => hops y (by simp [HInst.ops, Inst.args, hy]))
        obtain ⟨m₂, hm₂, hc₂⟩ := hrec b c₂ a₂ h2 (fun y hy => hops y (by simp [HInst.ops, Inst.args, hy]))
        refine ⟨BinOp.sub.eval 256 m₁ m₂, by simp [valInst, hm₁, hm₂, arithV], cg_iff.mpr ?_⟩
        rw [eval_sub_z]
        have e1 := cg_iff.mp hc₁
        have e2 := cg_iff.mp hc₂
        simp only [Nat.cast_add, Nat.cast_mul, natCast_negMod] at e1 e2 ⊢
        rw [e1, e2]; ring
      · cases h
    · cases h
  · -- mul
    next a b =>
    split at h
    · next hab =>
      split at h
      · next c₁ a₁ c₂ h1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simpa [suppInst] using hab, fun hops => ?_⟩
        obtain ⟨m₁, hm₁, hc₁⟩ := hrec a c₁ a₁ h1 (fun y hy => hops y (by simp [HInst.ops, Inst.args, hy]))
        obtain ⟨m₂, hm₂, hc₂⟩ := hrec b c₂ 0 h2 (fun y hy => hops y (by simp [HInst.ops, Inst.args, hy]))
        refine ⟨BinOp.mul.eval 256 m₁ m₂, by simp [valInst, hm₁, hm₂, arithV], cg_iff.mpr ?_⟩
        rw [eval_mul_z]
        have e1 := cg_iff.mp hc₁
        have e2 := cg_iff.mp hc₂
        push_cast at e1 e2 ⊢
        rw [e1, e2]; ring
      · cases h
    · cases h
  · cases h

theorem affI_sound (pt : Pt c g X b k e iv n) : ∀ (fuel : Nat) (o : Operand) (c₀ a₀ : Nat),
    affI g X iv fuel o = some (c₀, a₀) → (∀ x, o = .var x → DomAt g.skel g.dom b k x) → IdxAff e n o c₀ a₀ := by
  intro fuel
  induction fuel with
  | zero =>
    intro o c₀ a₀ h _
    cases o with
    | imm bits k' =>
      simp only [affI] at h
      split at h
      · next hb =>
        subst hb
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨k', rfl, by simp⟩
      · cases h
    | var x => simp [affI] at h
  | succ fuel ih =>
    intro o c₀ a₀ h hdom
    cases o with
    | imm bits k' =>
      simp only [affI] at h
      split at h
      · next hb =>
        subst hb
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨k', rfl, by simp⟩
      · cases h
    | var x =>
      have hx := hdom x rfl
      by_cases hiv : iv = some x
      · simp only [affI, hiv, if_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨n, by simp [H.evalOp, pt.hiv x hiv], by simp⟩
      · simp only [affI, hiv, if_false] at h
        obtain ⟨i, hdi, hst⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hs, hv⟩ := affIStep_sound pt ih hst
        obtain ⟨hops, w, hw, hval⟩ := pt.def_at hx hdi hs
        obtain ⟨m, hm, hmod⟩ := hv hops
        rw [hm] at hval
        cases hval
        exact ⟨m, by simpa [H.evalOp] using hw, hmod⟩

theorem affPStep_supp {structs : List (String × List Ty)} {X : List Nat} {base : Nat} {recP recI : Operand → Option (Nat × Nat)}
    {i : HInst} {r : Nat × Nat} (h : affPStep structs X base recP recI i = some r) : suppInst structs X i = true := by
  unfold affPStep at h
  split at h
  · next τ b y =>
    split at h
    · next hby =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hby
      split at h
      · next _ _ sz c₁ a₁ h1 _ => simp [suppInst, (by simpa using hby.2 : y ∈ X), h1]
      · cases h
    · cases h
  · next a t => simp [suppInst]
  · next a => simp [suppInst]
  · next a b =>
    split at h
    · next hb => simp [suppInst, hb]
    · cases h
  · next a b =>
    split at h
    · next hb => simp [suppInst, hb]
    · cases h
  · cases h

theorem affP_supp {structs : List (String × List Ty)} {g : HFunc} {X : List Nat} {base : Nat} {iv : Option Nat} {fuel x : Nat}
    {r : Nat × Nat} (h : affP structs g X base iv (fuel + 1) (.var x) = some r) (hxb : x ≠ base) :
    ∃ i, defInst g x = some i ∧ suppInst structs X i = true := by
  simp only [affP, hxb, if_false] at h
  obtain ⟨i, hdi, hst⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨i, hdi, affPStep_supp hst⟩

/-- The reading of an address statement is a statement of the spec, and its value is `addrF vb (c₀ + a₀ * n)` when its operands are
    in scope and read as their own readings say. -/
theorem affPStep_sound (pt : Pt c g X b k e iv n) {base : Nat} {vb : H.Val} (hvb : AddrOk vb) (hbase : e[base]? = some vb)
    {recP recI : Operand → Option (Nat × Nat)}
    (hP : ∀ (o : Operand) (c₀ a₀ : Nat), recP o = some (c₀, a₀) →
      (∀ x, o = .var x → DomAt g.skel g.dom b k x) → PtrAff e vb n o c₀ a₀)
    (hI : ∀ (o : Operand) (c₀ a₀ : Nat), recI o = some (c₀, a₀) →
      (∀ x, o = .var x → DomAt g.skel g.dom b k x) → IdxAff e n o c₀ a₀)
    {i : HInst} {c₀ a₀ : Nat} (h : affPStep c.structs X base recP recI i = some (c₀, a₀)) :
    suppInst c.structs X i = true ∧ ((∀ y, Operand.var y ∈ i.ops → DomAt g.skel g.dom b k y) →
      valInst c.structs e i = some (addrF vb (c₀ + a₀ * n))) := by
  unfold affPStep at h
  split at h
  · -- gep
    next τ b y =>
    split at h
    · next hby =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hby
      obtain ⟨rfl, hyX⟩ := hby
      split at h
      · next _ _ sz c₁ a₁ h1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp [suppInst, (by simpa using hyX : y ∈ X), h1], fun hops => ?_⟩
        obtain ⟨m, hm, hc⟩ := hI (.var y) c₁ a₁ h2 (fun z hz => by cases hz; exact hops y (by simp [HInst.ops]))
        simp only [H.evalOp] at hm
        simp only [valInst, hbase, hm, gepV_addrF h1 hvb 256 m]
        congr 1
        refine addrF_congr vb ?_
        have := cg_iff.mp hc
        push_cast at this ⊢
        rw [this]; ring
      · cases h
    · cases h
  · -- bitcast
    next a t =>
    refine ⟨by simp [suppInst], fun hops => ?_⟩
    have := hP (.var a) c₀ a₀ h (fun z hz => by cases hz; exact hops a (by simp [HInst.ops, Inst.args]))
    simp only [PtrAff, H.evalOp] at this
    simp only [valInst, this, Option.bind_some]
    exact castV_addrF (.inl ⟨rfl, t, rfl⟩) hvb _
  · -- ptr_to_int
    next a =>
    refine ⟨by simp [suppInst], fun hops => ?_⟩
    have := hP (.var a) c₀ a₀ h (fun z hz => by cases hz; exact hops a (by simp [HInst.ops, Inst.args]))
    simp only [PtrAff, H.evalOp] at this
    simp only [valInst, this, Option.bind_some]
    exact castV_addrF (.inr ⟨rfl, rfl⟩) hvb _
  · -- add
    next a b =>
    split at h
    · next hb =>
      split at h
      · next c₁ a₁ c₂ a₂ h1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp [suppInst, hb], fun hops => ?_⟩
        have h3 := hP a c₁ a₁ h1 (fun z hz => hops z (by simp [HInst.ops, Inst.args, hz]))
        obtain ⟨m, hm, hc⟩ := hI b c₂ a₂ h2 (fun z hz => hops z (by simp [HInst.ops, Inst.args, hz]))
        simp only [PtrAff] at h3
        simp only [valInst, h3, hm]
        refine arithV_add_addrF hvb ?_
        have := cg_iff.mp hc
        push_cast at this ⊢
        rw [this]; ring
      · cases h
    · cases h
  · -- sub
    next a b =>
    split at h
    · next hb =>
      split at h
      · next c₁ a₁ c₂ a₂ h1 h2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp [suppInst, hb], fun hops => ?_⟩
        have h3 := hP a c₁ a₁ h1 (fun z hz => hops z (by simp [HInst.ops, Inst.args, hz]))
        obtain ⟨m, hm, hc⟩ := hI b c₂ a₂ h2 (fun z hz => hops z (by simp [HInst.ops, Inst.args, hz]))
        simp only [PtrAff] at h3
        simp only [valInst, h3, hm]
        refine arithV_sub_addrF hvb ?_
        have := cg_iff.mp hc
        simp only [Nat.cast_add, Nat.cast_mul, natCast_negMod] at this ⊢
        rw [this]; ring
      · cases h
    · cases h
  · cases h

theorem affP_sound (pt : Pt c g X b k e iv n) {base : Nat} {vb : H.Val} (hvb : AddrOk vb) (hbase : e[base]? = some vb) :
    ∀ (fuel : Nat) (o : Operand) (c₀ a₀ : Nat), affP c.structs g X base iv fuel o = some (c₀, a₀) →
      (∀ x, o = .var x → DomAt g.skel g.dom b k x) → PtrAff e vb n o c₀ a₀ := by
  intro fuel
  induction fuel with
  | zero => intro o c₀ a₀ h _; simp [affP] at h
  | succ fuel ih =>
    intro o c₀ a₀ h hdom
    cases o with
    | imm bits k' => simp [affP] at h
    | var x =>
      have hx := hdom x rfl
      by_cases hxb : x = base
      · subst hxb
        simp only [affP, if_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [PtrAff, H.evalOp, hbase, Nat.zero_add, Nat.zero_mul, Nat.add_zero, addrF_zero hvb]
      · simp only [affP, hxb, if_false] at h
        obtain ⟨i, hdi, hst⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hs, hv⟩ := affPStep_sound pt hvb hbase ih (affI_sound pt fuel) hst
        obtain ⟨hops, w, hw, hval⟩ := pt.def_at hx hdi hs
        rw [hv hops] at hval
        cases hval
        simpa [PtrAff, H.evalOp] using hw

/-- The value of the statement that defines `x`, given its operands are in scope: the reading of `x`. -/
theorem affP_val (pt : Pt c g X b k e iv n) {base : Nat} {vb : H.Val} (hvb : AddrOk vb) (hbase : e[base]? = some vb)
    {fuel x : Nat} {r : Nat × Nat} (h : affP c.structs g X base iv (fuel + 1) (.var x) = some r) (hxb : x ≠ base)
    {i : HInst} (hdi : defInst g x = some i) (hops : ∀ y, Operand.var y ∈ i.ops → DomAt g.skel g.dom b k y) :
    valInst c.structs e i = some (addrF vb (r.1 + r.2 * n)) := by
  simp only [affP, hxb, if_false] at h
  obtain ⟨i', hdi', hst⟩ := Option.bind_eq_some_iff.mp h
  rw [hdi] at hdi'
  cases hdi'
  obtain ⟨-, hv⟩ := affPStep_sound pt hvb hbase (affP_sound pt hvb hbase fuel) (affI_sound pt fuel) hst
  exact hv hops

end sound

end Fe.Sonatina.Stage3.Place.LsrSpec
