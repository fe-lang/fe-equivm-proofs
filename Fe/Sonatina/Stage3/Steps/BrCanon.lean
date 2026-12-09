import Fe.Sonatina.Cfg.MiniAdce
import Fe.Sonatina.Cfg.Scope
import Fe.Sonatina.Stage3.Steps.CodeLoad
import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# `branch_canonicalize` (`s3/brcanon`)

Sonatina's `BranchCanonicalize` (`crates/codegen/src/optim/branch_canonicalize.rs`) rewrites the condition of a `br`.  Three
rewrites occur in the corpus, each at the end of a block, the comparison being the statement just before the `br` and
having no other use:

* `c.i1 = ne x y; br c T F` becomes `c'.i1 = eq x y; br c' F T`;
* `c.i1 = ne x 0.i256; br c T F` becomes `c'.i1 = is_zero x; br c' F T`;
* `c.i1 = eq x 1.i1; br c T F` becomes `br x T F` (the comparison removed).

`checkFunc f f'` checks that `f'` is `f` so rewritten at the blocks it chooses and equal elsewhere, and `checkFunc_sound` that
a pair it accepts is a refinement (`FuncSim` at `Rel.injSub`, as `S11a`, `S11b` and `CodeLoad`).  The environments are related on
the ids `f` and `f'` share (`EnvM`): `c`, which `f'` no longer defines, and `c'`, which `f` has no use for, stand for nothing.

**What `checkFunc` checks.**
- the same name, parameters and return types; the same blocks in the same order with the same ids;
- each block is equal, or a site of one of the three kinds (its phis are equal): the statements before the comparison are equal, the
  comparison and the new statement are as above, the targets are swapped as above, `c` is not named in `f'` and `c'` is not named
  in `f`, the declared type of `x` in `f'` is `i256` or a pointer type (second kind) or `i1` (third);
- no value of `f'` is declared at two types.

**Why the proof needs it.**  An unbound operand is stuck, which has no derivation: the output's `eq`/`is_zero` reads the operands the
input's `ne` reads, bound in both or in neither (`EnvM` on the shared ids).  `ne` is the negation of `eq` at every pair of scalars of one
width (pointers included: their words), stuck exactly when `eq` is.  `ne x 0.i256` is stuck unless `x` has 256 bits, while `is_zero x` is
not: the type of `x` gives the bits of its value (`Typed`: every value an environment of `f'` binds fits the type `f'` declares it at, which
`bindVals` checks and `declUnique` makes unambiguous), and so the width and, at `i1`, that its word is 0 or 1, which `eq x 1.i1` against
`br x` needs.
-/

namespace Fe.Sonatina.Stage3.Place.BrCanon

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.S11a (BodyIn dstOf execBody_nil execBody_full exec_stmt_ok bindVals_single)
open Fe.Sonatina.Stage3.Place.CodeLoad (renOp_id HInst.mapOps_id HStmt.mapOps_id HTerm.mapOps_id mapPhi_id_list mapM_pull)

/-! ## The sites -/

/-- A type of 256 bits: an integer of 256 bits or a pointer. -/
def word256 : Ty → Bool
  | .int 256 => true
  | .ptr _ => true
  | _ => false

/-- `c = ne x y; br c nz z` and `c' = eq x y; br c' z nz`, `c` not named in the output, `c'` not named in the input. -/
def neEq (ids ids' : List Nat) (b b' : HBlock) : Bool :=
  match b.term, b'.term, b.body.reverse, b'.body.reverse with
  | .base (.br (.var c) nz z), .base (.br (.var c₂) nz' z'),
    ⟨[(c₁, .int 1)], .base (.cmp .ne x y)⟩ :: pre, ⟨[(c₃, .int 1)], .base (.cmp .eq x' y')⟩ :: pre' =>
    c₁ == c && c₂ == c₃ && nz' == z && z' == nz && decide (x = x') && decide (y = y') && decide (pre = pre') &&
      !(ids'.contains c) && !(ids.contains c₃)
  | _, _, _, _ => false

/-- `c = ne x 0.i256; br c nz z` and `c' = is_zero x; br c' z nz`, `x` declared at 256 bits. -/
def neZero (ids ids' : List Nat) (decls : List (Nat × Ty)) (b b' : HBlock) : Bool :=
  match b.term, b'.term, b.body.reverse, b'.body.reverse with
  | .base (.br (.var c) nz z), .base (.br (.var c₂) nz' z'),
    ⟨[(c₁, .int 1)], .base (.cmp .ne (.var x) (.imm 256 0))⟩ :: pre,
    ⟨[(c₃, .int 1)], .base (.isZero (.var x'))⟩ :: pre' =>
    c₁ == c && c₂ == c₃ && nz' == z && z' == nz && x == x' && decide (pre = pre') &&
      !(ids'.contains c) && !(ids.contains c₃) && (decls.lookup x).any word256
  | _, _, _, _ => false

/-- `c = eq x 1.i1; br c nz z` and `br x nz z`, `x` declared at `i1`. -/
def eqOne (ids' : List Nat) (decls : List (Nat × Ty)) (b b' : HBlock) : Bool :=
  match b.term, b'.term, b.body.reverse with
  | .base (.br (.var c) nz z), .base (.br (.var x') nz' z'),
    ⟨[(c₁, .int 1)], .base (.cmp .eq (.var x) (.imm 1 1))⟩ :: pre =>
    c₁ == c && x == x' && nz' == nz && z' == z && decide (b'.body = pre.reverse) && !(ids'.contains c) &&
      decide (decls.lookup x = some (.int 1))
  | _, _, _ => false

/-- The block `b'` is the block `b`, or one of the three sites, with the same id and phis.  `ids` and `ids'` are the ids of the
    input and of the output, `decls` the declarations of the output. -/
def blockOk (ids ids' : List Nat) (decls : List (Nat × Ty)) (b b' : HBlock) : Bool :=
  decide (b' = b) ||
    (b'.id == b.id && decide (b'.phis = b.phis) && (neEq ids ids' b b' || neZero ids ids' decls b b' || eqOne ids' decls b b'))

def blocksOk (ids ids' : List Nat) (decls : List (Nat × Ty)) : List HBlock → List HBlock → Bool
  | [], [] => true
  | b :: bs, b' :: bs' => blockOk ids ids' decls b b' && blocksOk ids ids' decls bs bs'
  | _, _ => false

def neEqM (ids ids' : Steps.NatMap Unit) (b b' : HBlock) : Bool :=
  match b.term, b'.term, b.body.reverse, b'.body.reverse with
  | .base (.br (.var c) nz z), .base (.br (.var c₂) nz' z'),
    ⟨[(c₁, .int 1)], .base (.cmp .ne x y)⟩ :: pre, ⟨[(c₃, .int 1)], .base (.cmp .eq x' y')⟩ :: pre' =>
    c₁ == c && c₂ == c₃ && nz' == z && z' == nz && decide (x = x') && decide (y = y') && decide (pre = pre') &&
      (ids'.find? c).isNone && (ids.find? c₃).isNone
  | _, _, _, _ => false

theorem neEqM_eq (f f' : HFunc) (b b' : HBlock) : neEqM f.idSet f'.idSet b b' = neEq f.ids f'.ids b b' := by
  simp only [neEqM, neEq, HFunc.not_in_idSet]

def neZeroM (ids ids' : Steps.NatMap Unit) (tys : Steps.NatMap Ty) (b b' : HBlock) : Bool :=
  match b.term, b'.term, b.body.reverse, b'.body.reverse with
  | .base (.br (.var c) nz z), .base (.br (.var c₂) nz' z'),
    ⟨[(c₁, .int 1)], .base (.cmp .ne (.var x) (.imm 256 0))⟩ :: pre,
    ⟨[(c₃, .int 1)], .base (.isZero (.var x'))⟩ :: pre' =>
    c₁ == c && c₂ == c₃ && nz' == z && z' == nz && x == x' && decide (pre = pre') &&
      (ids'.find? c).isNone && (ids.find? c₃).isNone && (tys.find? x).any word256
  | _, _, _, _ => false

theorem neZeroM_eq (f f' : HFunc) (b b' : HBlock) :
    neZeroM f.idSet f'.idSet f'.tyMap b b' = neZero f.ids f'.ids f'.decls b b' := by
  simp only [neZeroM, neZero, HFunc.not_in_idSet, HFunc.tyMap_find?]

def eqOneM (ids' : Steps.NatMap Unit) (tys : Steps.NatMap Ty) (b b' : HBlock) : Bool :=
  match b.term, b'.term, b.body.reverse with
  | .base (.br (.var c) nz z), .base (.br (.var x') nz' z'),
    ⟨[(c₁, .int 1)], .base (.cmp .eq (.var x) (.imm 1 1))⟩ :: pre =>
    c₁ == c && x == x' && nz' == nz && z' == z && decide (b'.body = pre.reverse) && (ids'.find? c).isNone &&
      decide (tys.find? x = some (.int 1))
  | _, _, _ => false

theorem eqOneM_eq (f' : HFunc) (b b' : HBlock) :
    eqOneM f'.idSet f'.tyMap b b' = eqOne f'.ids f'.decls b b' := by
  simp only [eqOneM, eqOne, HFunc.not_in_idSet, HFunc.tyMap_find?]

def blockOkM (ids ids' : Steps.NatMap Unit) (tys : Steps.NatMap Ty) (b b' : HBlock) : Bool :=
  decide (b' = b) ||
    (b'.id == b.id && decide (b'.phis = b.phis) && (neEqM ids ids' b b' || neZeroM ids ids' tys b b' || eqOneM ids' tys b b'))

def blocksOkM (ids ids' : Steps.NatMap Unit) (tys : Steps.NatMap Ty) : List HBlock → List HBlock → Bool
  | [], [] => true
  | b :: bs, b' :: bs' => blockOkM ids ids' tys b b' && blocksOkM ids ids' tys bs bs'
  | _, _ => false

theorem blocksOkM_eq (f f' : HFunc) : ∀ bs bs', blocksOkM f.idSet f'.idSet f'.tyMap bs bs' = blocksOk f.ids f'.ids f'.decls bs bs'
  | [], [] => rfl
  | b :: bs, b' :: bs' => by
    simp only [blocksOkM, blocksOk, blockOkM, blockOk, neEqM_eq, neZeroM_eq, eqOneM_eq, blocksOkM_eq]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

/-- No value is declared at two types. -/
def declUniqueB (f : HFunc) : Bool :=
  let T := f.tyMap
  f.decls.all fun p => T.find? p.1 == some p.2

def checkFunc (f f' : HFunc) : Bool :=
  f'.name == f.name && decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
    (let tys' := f'.tyMap
     blocksOkM f.idSet f'.idSet tys' f.blocks f'.blocks && f'.decls.all fun p => tys'.find? p.1 == some p.2)

/-! ### What the check accepts -/

theorem neEq_spec {ids ids' : List Nat} {b b' : HBlock} (h : neEq ids ids' b b' = true) :
    ∃ pre c c' x y nz z, b.body = pre ++ [⟨[(c, .int 1)], .base (.cmp .ne x y)⟩] ∧
      b.term = .base (.br (.var c) nz z) ∧
      b'.body = pre ++ [⟨[(c', .int 1)], .base (.cmp .eq x y)⟩] ∧ b'.term = .base (.br (.var c') z nz) ∧
      c ∉ ids' ∧ c' ∉ ids := by
  unfold neEq at h
  split at h
  · rename_i c nz z c₂ nz' z' c₁ x y pre c₃ x' y' pre' hbt hbt' hbb hbb'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    subst h1 h2 h3 h4 h5 h6 h7
    refine ⟨pre.reverse, c₁, c₂, x, y, z', nz', ?_, hbt, ?_, hbt', by simpa using h8, by simpa using h9⟩
    · rw [← List.reverse_reverse b.body, hbb]; simp
    · rw [← List.reverse_reverse b'.body, hbb']; simp
  · cases h

theorem neZero_spec {ids ids' : List Nat} {decls : List (Nat × Ty)} {b b' : HBlock}
    (h : neZero ids ids' decls b b' = true) :
    ∃ pre c c' x nz z, b.body = pre ++ [⟨[(c, .int 1)], .base (.cmp .ne (.var x) (.imm 256 0))⟩] ∧
      b.term = .base (.br (.var c) nz z) ∧
      b'.body = pre ++ [⟨[(c', .int 1)], .base (.isZero (.var x))⟩] ∧ b'.term = .base (.br (.var c') z nz) ∧
      c ∉ ids' ∧ c' ∉ ids ∧ ∃ t, decls.lookup x = some t ∧ word256 t = true := by
  unfold neZero at h
  split at h
  · rename_i c nz z c₂ nz' z' c₁ x pre c₃ x' pre' hbt hbt' hbb hbb'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
    subst h1 h2 h3 h4 h5 h6
    refine ⟨pre.reverse, c₁, c₂, x, z', nz', ?_, hbt, ?_, hbt', by simpa using h7, by simpa using h8, ?_⟩
    · rw [← List.reverse_reverse b.body, hbb]; simp
    · rw [← List.reverse_reverse b'.body, hbb']; simp
    · cases hl : decls.lookup x with
      | none => rw [hl] at h9; cases h9
      | some t => rw [hl] at h9; exact ⟨t, rfl, h9⟩
  · cases h

theorem eqOne_spec {ids' : List Nat} {decls : List (Nat × Ty)} {b b' : HBlock}
    (h : eqOne ids' decls b b' = true) :
    ∃ pre c x nz z, b.body = pre ++ [⟨[(c, .int 1)], .base (.cmp .eq (.var x) (.imm 1 1))⟩] ∧
      b.term = .base (.br (.var c) nz z) ∧ b'.body = pre ∧ b'.term = .base (.br (.var x) nz z) ∧
      c ∉ ids' ∧ decls.lookup x = some (.int 1) := by
  unfold eqOne at h
  split at h
  · rename_i c nz z x' nz' z' c₁ x pre hbt hbt' hbb
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    subst h1 h2 h3 h4
    refine ⟨pre.reverse, c₁, x, nz', z', ?_, hbt, h5, hbt', by simpa using h6, h7⟩
    rw [← List.reverse_reverse b.body, hbb]; simp
  · cases h

/-- An aligned pair of blocks: the same block, or one of the three sites. -/
def BlkSpec (ids ids' : List Nat) (decls : List (Nat × Ty)) (b' b : HBlock) : Prop :=
  b' = b ∨ (b'.id = b.id ∧ b'.phis = b.phis ∧
    ((∃ pre c c' x y nz z, b.body = pre ++ [⟨[(c, .int 1)], .base (.cmp .ne x y)⟩] ∧
        b.term = .base (.br (.var c) nz z) ∧
        b'.body = pre ++ [⟨[(c', .int 1)], .base (.cmp .eq x y)⟩] ∧ b'.term = .base (.br (.var c') z nz) ∧
        c ∉ ids' ∧ c' ∉ ids) ∨
     (∃ pre c c' x nz z, b.body = pre ++ [⟨[(c, .int 1)], .base (.cmp .ne (.var x) (.imm 256 0))⟩] ∧
        b.term = .base (.br (.var c) nz z) ∧
        b'.body = pre ++ [⟨[(c', .int 1)], .base (.isZero (.var x))⟩] ∧ b'.term = .base (.br (.var c') z nz) ∧
        c ∉ ids' ∧ c' ∉ ids ∧ ∃ t, decls.lookup x = some t ∧ word256 t = true) ∨
     (∃ pre c x nz z, b.body = pre ++ [⟨[(c, .int 1)], .base (.cmp .eq (.var x) (.imm 1 1))⟩] ∧
        b.term = .base (.br (.var c) nz z) ∧ b'.body = pre ∧ b'.term = .base (.br (.var x) nz z) ∧
        c ∉ ids' ∧ decls.lookup x = some (.int 1))))

theorem blockOk_spec {ids ids' : List Nat} {decls : List (Nat × Ty)} {b b' : HBlock}
    (h : blockOk ids ids' decls b b' = true) : BlkSpec ids ids' decls b' b := by
  unfold blockOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | ⟨⟨hid, hph⟩, hs⟩
  · exact .inl h
  · refine .inr ⟨hid, hph, ?_⟩
    rcases hs with (hs | hs) | hs
    · exact .inl (neEq_spec hs)
    · exact .inr (.inl (neZero_spec hs))
    · exact .inr (.inr (eqOne_spec hs))

theorem blocksOk_spec {ids ids' : List Nat} {decls : List (Nat × Ty)} :
    ∀ {bs bs' : List HBlock}, blocksOk ids ids' decls bs bs' = true →
      List.Forall₂ (BlkSpec ids ids' decls) bs' bs
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [blocksOk] at h
  | _ :: _, [], h => by simp [blocksOk] at h
  | b :: bs, b' :: bs', h => by
    simp only [blocksOk, Bool.and_eq_true] at h
    exact .cons (blockOk_spec h.1) (blocksOk_spec h.2)

theorem find_aligned {ids ids' : List Nat} {decls : List (Nat × Ty)} {id : Nat} :
    ∀ {bs' bs : List HBlock}, List.Forall₂ (BlkSpec ids ids' decls) bs' bs → ∀ {ob : HBlock},
      bs'.find? (·.id == id) = some ob →
      ∃ bb, bs.find? (·.id == id) = some bb ∧ BlkSpec ids ids' decls ob bb
  | _, _, .nil, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, _, hb => by
    have hid : a'.id = a.id := by
      rcases hr with h | ⟨h, -⟩
      · rw [h]
      · exact h
    simp only [List.find?_cons] at hb ⊢
    rw [hid] at hb
    cases hid' : (a.id == id) with
    | true => rw [hid'] at hb; cases hb; exact ⟨a, rfl, hr⟩
    | false => rw [hid'] at hb; exact find_aligned hl hb

theorem head_aligned {ids ids' : List Nat} {decls : List (Nat × Ty)} :
    ∀ {bs' bs : List HBlock}, List.Forall₂ (BlkSpec ids ids' decls) bs' bs → ∀ {b' : HBlock},
      bs'.head? = some b' → ∃ b, bs.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by
    cases h
    refine ⟨b, rfl, ?_⟩
    rcases hr with h | ⟨h, -⟩
    · rw [h]
    · exact h

theorem declUnique_of {f : HFunc} (h : declUniqueB f = true) : DeclUnique f := by
  intro v t₁ t₂ h₁ h₂
  unfold declUniqueB at h
  have a₁ := List.all_eq_true.mp h (v, t₁) h₁
  have a₂ := List.all_eq_true.mp h (v, t₂) h₂
  simp only [HFunc.tyMap_find?, beq_iff_eq] at a₁ a₂
  rw [a₁] at a₂
  exact Option.some.inj a₂

theorem checkFunc_spec {f f' : HFunc} (h : checkFunc f f' = true) :
    f'.name = f.name ∧ f'.params = f.params ∧
      List.Forall₂ (BlkSpec f.ids f'.ids f'.decls) f'.blocks f.blocks ∧ DeclUnique f' := by
  simp only [checkFunc, blocksOkM_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h4, h5⟩ := h
  exact ⟨h1, h2, blocksOk_spec h4, declUnique_of (by simpa [declUniqueB] using h5)⟩

/-! ## The simulation -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

/-! ### Typing

Every value an environment of `f'` binds fits each type `f'` declares it at: `bindVals` checks it for each result, phi and
parameter, and `DeclUnique` says a value has one declared type. -/

def Typed (f : HFunc) (structs : List (String × List Ty)) (e : HEnv) : Prop :=
  ∀ k v, e[k]? = some v → ∀ ty, f.Decl k ty → v.fitsIn structs ty = true

theorem Typed.empty {f : HFunc} {structs : List (String × List Ty)} : Typed f structs {} :=
  fun k v h => by simp at h

theorem Typed.bindVals {f : HFunc} {structs : List (String × List Ty)} {e e₁ : HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} (hU : DeclUnique f) (he : Typed f structs e) (hds : ∀ d ∈ ds, f.Decl d.1 d.2)
    (h : H.bindVals structs e ds vs = some e₁) : Typed f structs e₁ := by
  obtain ⟨hframe, hnew⟩ := bindVals_get h
  intro k v hk ty hty
  by_cases hm : k ∈ ds.map (·.1)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    obtain ⟨val, d', hd', hdk, hget, hfit⟩ := hnew d hd
    rw [hget] at hk
    obtain rfl := Option.some.inj hk
    have := hU d.1 ty d'.2 hty (by rw [← hdk]; exact hds d' hd')
    rw [this]
    exact hfit
  · rw [hframe k hm] at hk
    exact he k v hk ty hty

theorem Typed.enter {f : HFunc} {structs : List (String × List Ty)} {e e₁ : HEnv} {prev : Option Nat} {b : HBlock}
    (hU : DeclUnique f) (he : Typed f structs e) (hph : ∀ φ ∈ b.phis, f.Decl φ.dst φ.ty)
    (h : H.enter structs e prev b = some e₁) : Typed f structs e₁ := by
  rw [enter_phiVals] at h
  rcases hv : phiVals e prev b.phis with _ | vs
  · rw [hv] at h; simp at h
  · rw [hv] at h
    simp only [Option.bind_some] at h
    exact he.bindVals hU (fun d hd => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      exact hph φ hφ) h

/-- A block's statements keep the environment typed. -/
theorem Typed_exec {f : HFunc} (hU : DeclUnique f) {C : CallRel (HLang c I)} :
    ∀ (body : List HStmt), (∀ s ∈ body, ∀ d ∈ s.dsts, f.Decl d.1 d.2) →
      ∀ {e : HEnv} {st : H.State} {e₂ : HEnv} {st₂ : H.State},
      Typed f c.structs e → ExecBodyO (HLang c I) C e body st (.cont e₂ st₂) → Typed f c.structs e₂
  | [], _, e, st, e₂, st₂, hw, h => by
    have := execBody_nil h
    cases this
    exact hw
  | s :: rest, hb, e, st, e₂, st₂, hw, h => by
    have hs : ∀ d ∈ s.dsts, f.Decl d.1 d.2 := hb s (List.mem_cons_self ..)
    have hrest : ∀ t ∈ rest, ∀ d ∈ t.dsts, f.Decl d.1 d.2 := fun t ht => hb t (List.mem_cons_of_mem _ ht)
    rcases execBody_full h with ⟨vs, st₁, e₁, hstep, hbind, hr⟩ | ⟨x, _, ho⟩ |
        ⟨g, as, vs, rs, st₁, e₁, _, _, _, hbind, hr⟩ | ⟨g, as, vs, x, _, _, _, ho⟩
    · exact Typed_exec hU rest hrest (hw.bindVals hU hs hbind) hr
    · cases ho
    · exact Typed_exec hU rest hrest (hw.bindVals hU hs hbind) hr
    · cases ho

/-! ### Statements that are the same -/

/-- An unchanged statement: the output runs it as the input does, the environments and states stay related, and the rest is
    matched by `K`. -/
theorem unch_sim {keys : List Nat} {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.injSub c I) C' C)
    {s : HStmt} {rest rest' : List HStmt} {ρ : Inj} {e' e : HEnv} {st' st : H.State}
    {o' : BOut H.Val H.State H.Outcome}
    (hins : KeysOps keys s.inst.ops ∧ ∀ d ∈ s.dsts, d.1 ∈ keys) (he : EnvM keys id ρ e' e)
    (hs : StRel ρ st' st) (h : ExecBodyO (HLang c I) C' e' (s :: rest') st' o')
    (K : ∀ (ρ' : Inj) (e₁' e₁ : HEnv) (st₁' st₁ : H.State), Inj.le ρ ρ' →
      EnvM keys id ρ' e₁' e₁ → StRel ρ' st₁' st₁ → ExecBodyO (HLang c I) C' e₁' rest' st₁' o' →
      ∃ b, ExecBodyO (HLang c I) C e₁ rest st₁ b ∧ (Rel.injWith c I (EnvM keys id)).bref ρ' o' b) :
    ∃ b, ExecBodyO (HLang c I) C e (s :: rest) st b ∧ (Rel.injWith c I (EnvM keys id)).bref ρ o' b := by
  have hplain : ∀ d ∈ s.dsts, Plain keys id d.1 := fun d hd => ⟨hins.2 d hd, rfl, fun k _ hk => hk⟩
  rcases execBody_full h with ⟨vs', st₁', e₁', hstep, hb, hr⟩ | ⟨x', hstep, rfl⟩ |
      ⟨g, as', vs', rs', st₁', e₁', hcall, ha, hc, hb, hr⟩ | ⟨g, as', vs', x', hcall, ha, hc, rfl⟩
  · have hstep' : HStep c I e' st' (s.mapOps (renOp id)) (.ok vs' st₁') := by
      rw [HStmt.mapOps_id]; exact hstep
    obtain ⟨r, hr₀, hrel⟩ := S11a.stmt_sim hs he hins.1 hstep'
    cases r with
    | halt x => exact ⟨_, .halt hr₀, .inl ⟨x, rfl, hrel⟩⟩
    | ok vs st₁ =>
      obtain ⟨ρ', hle, hvs, hst₁⟩ := hrel
      obtain ⟨e₁, he₁, hrel₁⟩ := (he.mono hle).bindVals c.structs hvs hplain hb
      obtain ⟨b, hb₀, hbr⟩ := K ρ' e₁' e₁ st₁' st₁ hle hrel₁ hst₁ hr
      exact ⟨b, .step hr₀ he₁ hb₀, Rel.bref_weaken hle hbr⟩
  · have hstep' : HStep c I e' st' (s.mapOps (renOp id)) (.halt x') := by
      rw [HStmt.mapOps_id]; exact hstep
    obtain ⟨r, hr₀, hrel⟩ := S11a.stmt_sim hs he hins.1 hstep'
    cases r with
    | ok vs st₁ => exact hrel.elim
    | halt x =>
      have hx : x' = x := hrel
      subst hx
      exact ⟨_, .halt hr₀, .inr rfl⟩
  · have hargs : as'.mapM (H.evalOp (pullEnv keys id e')) = some vs' := by
      rw [mapM_pull (fun o ho => hins.1 o (by simpa [hcall, HInst.ops, Inst.args] using ho))]
      exact ha
    obtain ⟨vs, hvs, hrel⟩ := mapM_evalOp_rel he.pull as' hargs
    obtain ⟨o, ho, hor⟩ := hC ρ g vs' vs st' st _ hrel hs hc
    have hcs : hSyn.call? s = some (g, as') := hSyn_call.mpr hcall
    rcases hor with ⟨x, rfl, hx⟩ | hor
    · exact ⟨_, .callHalt hcs hvs ho, .inl ⟨x, rfl, hx⟩⟩
    · cases o with
      | halt x => exact hor.elim
      | ret rs st₁ =>
        obtain ⟨ρ', hle, hrs, hst₁⟩ := hor
        obtain ⟨e₁, he₁, hrel₁⟩ := (he.mono hle).bindVals c.structs hrs hplain hb
        obtain ⟨b, hb₀, hbr⟩ := K ρ' e₁' e₁ st₁' st₁ hle hrel₁ hst₁ hr
        exact ⟨b, .call hcs hvs ho he₁ hb₀, Rel.bref_weaken hle hbr⟩
  · have hargs : as'.mapM (H.evalOp (pullEnv keys id e')) = some vs' := by
      rw [mapM_pull (fun o ho => hins.1 o (by simpa [hcall, HInst.ops, Inst.args] using ho))]
      exact ha
    obtain ⟨vs, hvs, hrel⟩ := mapM_evalOp_rel he.pull as' hargs
    obtain ⟨o, ho, hor⟩ := hC ρ g vs' vs st' st _ hrel hs hc
    have hcs : hSyn.call? s = some (g, as') := hSyn_call.mpr hcall
    rcases hor with ⟨x, rfl, hx⟩ | hor
    · exact ⟨_, .callHalt hcs hvs ho, .inl ⟨x, rfl, hx⟩⟩
    · cases o with
      | ret rs st₁ => exact hor.elim
      | halt x =>
        have hx : x' = x := hor
        subst hx
        exact ⟨_, .callHalt hcs hvs ho, .inr rfl⟩

/-- The same statements: the output's run is matched by the input's. -/
theorem body_id_sim {keys : List Nat} {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.injSub c I) C' C) :
    ∀ (body : List HStmt), (∀ s ∈ body, KeysOps keys s.inst.ops ∧ ∀ d ∈ s.dsts, d.1 ∈ keys) →
      ∀ (ρ : Inj) (e' e : HEnv) (st' st : H.State) (o' : BOut H.Val H.State H.Outcome),
        EnvM keys id ρ e' e → StRel ρ st' st → ExecBodyO (HLang c I) C' e' body st' o' →
        ∃ b, ExecBodyO (HLang c I) C e body st b ∧ (Rel.injWith c I (EnvM keys id)).bref ρ o' b
  | [], _, ρ, e', e, st', st, o', he, hs, h => by
    have := execBody_nil h
    subst this
    exact ⟨_, .nil, .inr ⟨ρ, Inj.le_refl ρ, he, hs⟩⟩
  | s :: rest, hin, ρ, e', e, st', st, o', he, hs, h =>
    unch_sim hC (hin s (List.mem_cons_self ..)) he hs h
      fun ρ' e₁' e₁ st₁' st₁ _ he₁ hs₁ hr =>
        body_id_sim hC rest (fun t ht => hin t (List.mem_cons_of_mem _ ht)) ρ' e₁' e₁ st₁' st₁ o' he₁ hs₁ hr

/-! ### What the three instructions do -/

theorem stepInst_cmp_shape (e : HEnv) (st : H.State) (cop : CmpOp) (a b : Operand) :
    (∃ x y, H.evalOp e a = some x ∧ H.evalOp e b = some y ∧ x.isScalar = true ∧ y.isScalar = true ∧
      x.bits = y.bits ∧
      H.stepInst c I e st (.base (.cmp cop a b)) =
        .ok [.int 1 (if cop.eval x.bits (st.word x) (st.word y) then 1 else 0)] st) ∨
      stuckI (H.stepInst c I e st (.base (.cmp cop a b))) = true := by
  rcases ha : H.evalOp e a with _ | x
  · right; simp [H.stepInst, ha, stuckI]
  rcases hb : H.evalOp e b with _ | y
  · right
    by_cases hx : x.isScalar = true
    · simp [H.stepInst, ha, hb, hx, stuckI]
    · simp [H.stepInst, ha, hx, stuckI]
  by_cases hx : x.isScalar = true
  swap
  · right; simp [H.stepInst, ha, hx, stuckI]
  by_cases hy : y.isScalar = true
  swap
  · right; simp [H.stepInst, ha, hb, hx, hy, stuckI]
  by_cases hbits : x.bits = y.bits
  · left; exact ⟨x, y, rfl, rfl, hx, hy, hbits, by simp [H.stepInst, ha, hb, hx, hy, hbits]⟩
  · right; simp [H.stepInst, ha, hb, hx, hy, hbits, stuckI]

theorem stepInst_isZero_shape (e : HEnv) (st : H.State) (a : Operand) :
    (∃ x, H.evalOp e a = some x ∧ x.isScalar = true ∧
      H.stepInst c I e st (.base (.isZero a)) = .ok [.int 1 (if st.word x == 0 then 1 else 0)] st) ∨
      stuckI (H.stepInst c I e st (.base (.isZero a))) = true := by
  rcases ha : H.evalOp e a with _ | x
  · right; simp [H.stepInst, ha, stuckI]
  by_cases hx : x.isScalar = true
  · left; exact ⟨x, rfl, hx, by simp [H.stepInst, ha, hx]⟩
  · right; simp [H.stepInst, ha, hx, stuckI]

/-! ### The tail of a site block -/

theorem bindVals_single_inv {structs : List (String × List Ty)} {e e₁ : HEnv} {d : Nat × Ty} {v : H.Val}
    (h : H.bindVals structs e [d] [v] = some e₁) : e₁ = e.insert d.1 v ∧ v.fitsIn structs d.2 = true := by
  unfold H.bindVals at h
  split at h
  · rename_i hc
    cases h
    simp only [List.length_cons, List.length_nil, Bool.and_eq_true, beq_iff_eq, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil] at hc
    exact ⟨by simp [List.foldl], by simpa using hc.2⟩
  · cases h

theorem stepInst_pull {keys : List Nat} {e : HEnv} {st : H.State} {i : HInst} (hk : KeysOps keys i.ops) :
    H.stepInst c I (pullEnv keys id e) st i = H.stepInst c I e st i := by
  have := stepInst_mapOps c I st (renOp id) (e₁ := pullEnv keys id e) (e₂ := e) i (fun o ho => by
    rw [renOp_id, evalOp_pull (hk o ho), renOp_id])
  rwa [HInst.mapOps_id] at this

theorem stepTerm_br_var {e : HEnv} {st : H.State} {c₀ k b nz z : Nat} (h : e[c₀]? = some (.int k b)) :
    H.stepTerm I e st (.base (.br (.var c₀) nz z)) = .goto (if b != 0 then nz else z) := by
  simp [H.stepTerm, H.evalOp, h, H.Val.isScalar, H.State.word, H.Val.word]

theorem stepTerm_br_some {e : HEnv} {st : H.State} {o : Operand} {nz z : Nat} {r : TRes H.Val H.State H.Outcome}
    (h : hTRes st (H.stepTerm I e st (.base (.br o nz z))) = some r) :
    ∃ v, H.evalOp e o = some v ∧ v.isScalar = true ∧ r = .goto (if st.word v != 0 then nz else z) st := by
  simp only [H.stepTerm] at h
  rcases ho : H.evalOp e o with _ | v
  · simp [ho, hTRes] at h
  · by_cases hv : v.isScalar = true
    · simp only [ho, hv, ite_true, hTRes, Option.some.injEq] at h
      exact ⟨v, rfl, hv, h.symm⟩
    · simp [ho, hv, hTRes] at h

theorem EnvM.ins {keys : List Nat} {ρ : Inj} {e' e : HEnv} (he : EnvM keys id ρ e' e) {c' c₀ : Nat} {v' v : H.Val}
    (hc' : c' ∉ keys) (hc : c₀ ∉ keys) : EnvM keys id ρ (e'.insert c' v') (e.insert c₀ v) := by
  intro k hk w' hw
  have hkc' : c' ≠ k := fun h => hc' (h ▸ hk)
  rw [show id k = k from rfl, insert_get, ite_eq_right hkc'] at hw
  obtain ⟨w, hw₂, hr⟩ := he k hk w' hw
  have hkc : c₀ ≠ k := fun h => hc (h ▸ hk)
  exact ⟨w, by rw [insert_get, ite_eq_right hkc]; exact hw₂, hr⟩

theorem EnvM.ins_right {keys : List Nat} {ρ : Inj} {e' e : HEnv} (he : EnvM keys id ρ e' e) {c₀ : Nat} {v : H.Val}
    (hc : c₀ ∉ keys) : EnvM keys id ρ e' (e.insert c₀ v) := by
  intro k hk w' hw
  obtain ⟨w, hw₂, hr⟩ := he k hk w' hw
  have hkc : c₀ ≠ k := fun h => hc (h ▸ hk)
  exact ⟨w, by rw [insert_get, ite_eq_right hkc]; exact hw₂, hr⟩

/-- The tail of a site block (what the output runs after the common statements, and its terminator) against the input's: where
    the output's terminator goes after its tail, the input's does after the input's tail, to related environments and states. -/
def Win (keys : List Nat) (C' C : CallRel (HLang c I)) (tl' tl : List HStmt) (t' t : HTerm) (ρ : Inj)
    (e₁' e₁ : HEnv) (st₁' st₁ : H.State) : Prop :=
  ∀ e₂' st₂' (r' : TRes H.Val H.State H.Outcome), ExecBodyO (HLang c I) C' e₁' tl' st₁' (.cont e₂' st₂') →
    hTRes st₂' (H.stepTerm I e₂' st₂' t') = some r' →
    ∃ e₂ st₂ d, ExecBodyO (HLang c I) C e₁ tl st₁ (.cont e₂ st₂) ∧ EnvM keys id ρ e₂' e₂ ∧ StRel ρ st₂' st₂ ∧
      r' = .goto d st₂' ∧ hTRes st₂ (H.stepTerm I e₂ st₂ t) = some (.goto d st₂)

/-- A comparison statement does not halt. -/
theorem nohalt_cmp {C' : CallRel (HLang c I)} {e : HEnv} {st : H.State} {cop : CmpOp} {x y : Operand} {d : Nat × Ty}
    {o : H.Outcome} (h : ExecBodyO (HLang c I) C' e [⟨[d], .base (.cmp cop x y)⟩] st (.halt o)) : False := by
  obtain ⟨vals, st₁, e₁, hi, hb, hr⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp) (by simp)
    (by
      rcases stepInst_cmp_shape (c := c) (I := I) e st cop x y with ⟨_, _, _, _, _, _, _, heq⟩ | hst
      · exact .inl ⟨_, _, heq⟩
      · exact .inr hst) h
  cases execBody_nil hr

theorem nohalt_isZero {C' : CallRel (HLang c I)} {e : HEnv} {st : H.State} {x : Operand} {d : Nat × Ty}
    {o : H.Outcome} (h : ExecBodyO (HLang c I) C' e [⟨[d], .base (.isZero x)⟩] st (.halt o)) : False := by
  obtain ⟨vals, st₁, e₁, hi, hb, hr⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp) (by simp)
    (by
      rcases stepInst_isZero_shape (c := c) (I := I) e st x with ⟨_, _, _, heq⟩ | hst
      · exact .inl ⟨_, _, heq⟩
      · exact .inr hst) h
  cases execBody_nil hr

theorem win_neEq {keys : List Nat} {C' C : CallRel (HLang c I)} {ρ : Inj} {e₁' e₁ : HEnv} {st₁' st₁ : H.State}
    {x y : Operand} {c₀ c' nz z : Nat} (he : EnvM keys id ρ e₁' e₁) (hs : StRel ρ st₁' st₁)
    (hk : KeysOps keys [x, y]) (hc : c₀ ∉ keys) (hc' : c' ∉ keys) :
    Win keys C' C [⟨[(c', .int 1)], .base (.cmp .eq x y)⟩] [⟨[(c₀, .int 1)], .base (.cmp .ne x y)⟩]
      (.base (.br (.var c') z nz)) (.base (.br (.var c₀) nz z)) ρ e₁' e₁ st₁' st₁ := by
  intro e₂' st₂' r' h hr'
  have hkops : KeysOps keys (HInst.base (Inst.cmp CmpOp.eq x y)).ops := by simpa [HInst.ops, Inst.args] using hk
  obtain ⟨vals, st₂'', e₂'', hi, hb, hr⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp) (by simp)
    (by
      rcases stepInst_cmp_shape (c := c) (I := I) e₁' st₁' .eq x y with ⟨_, _, _, _, _, _, _, heq⟩ | hst
      · exact .inl ⟨_, _, heq⟩
      · exact .inr hst) h
  obtain ⟨rfl, rfl⟩ := BOut.cont.inj (execBody_nil hr)
  -- the input's `eq`, related to the output's
  have hrel := stepInst_rel c I hs he.pull (.base (.cmp .eq x y))
  rw [stepInst_pull hkops, hi] at hrel
  rcases hy : H.stepInst c I e₁ st₁ (.base (.cmp .eq x y)) with vs | ex | _ | _ | _ <;> rw [hy] at hrel <;>
    simp only [IResRel] at hrel
  obtain ⟨hvs, hst₂⟩ := hrel
  rcases stepInst_cmp_shape (c := c) (I := I) e₁' st₁' .eq x y with ⟨x₁, y₁, -, -, -, -, -, hq⟩ | hst
  swap
  · rw [hi] at hst; simp [stuckI] at hst
  rw [hq] at hi
  obtain ⟨rfl, rfl⟩ := IRes.ok.inj hi
  obtain ⟨hbe, -⟩ := bindVals_single_inv hb
  subst hbe
  rcases stepInst_cmp_shape (c := c) (I := I) e₁ st₁ .eq x y with ⟨x₀, y₀, hx₀, hy₀, hsx, hsy, hbb, hq₀⟩ | hst
  swap
  · rw [hy] at hst; simp [stuckI] at hst
  rw [hq₀] at hy
  obtain ⟨rfl, rfl⟩ := IRes.ok.inj hy
  have hint : ∀ {a b : Nat}, ValRel ρ (.int 1 a) (.int 1 b) → a = b := fun h => by cases h; rfl
  obtain ⟨hv, -⟩ := List.forall₂_cons.mp hvs
  have hn := hint hv
  have hne : H.stepInst c I e₁ st₁ (.base (.cmp .ne x y)) =
      .ok [.int 1 (if CmpOp.ne.eval x₀.bits (st₁.word x₀) (st₁.word y₀) then 1 else 0)] st₁ := by
    simp [H.stepInst, hx₀, hy₀, hsx, hsy, hbb]
  have hcases : ∀ a b d : Nat,
      ((if CmpOp.eq.eval a b d = true then 1 else 0 : Nat) = 1 ∧ (if CmpOp.ne.eval a b d = true then 1 else 0 : Nat) = 0) ∨
      ((if CmpOp.eq.eval a b d = true then 1 else 0 : Nat) = 0 ∧ (if CmpOp.ne.eval a b d = true then 1 else 0 : Nat) = 1) := by
    intro a b d
    by_cases h : b = d <;> simp [CmpOp.eval, h]
  have hc2 := hcases x₀.bits (st₁.word x₀) (st₁.word y₀)
  generalize (if CmpOp.eq.eval x₁.bits (st₁'.word x₁) (st₁'.word y₁) = true then 1 else 0 : Nat) = n at hn hb h hr hr' ⊢
  generalize (if CmpOp.eq.eval x₀.bits (st₁.word x₀) (st₁.word y₀) = true then 1 else 0 : Nat) = n₀ at hn hc2 ⊢
  generalize (if CmpOp.ne.eval x₀.bits (st₁.word x₀) (st₁.word y₀) = true then 1 else 0 : Nat) = n' at hne hc2 ⊢
  subst hn
  have hlt : n' < 2 := by omega
  have hbind := bindVals_single c.structs e₁ c₀ (.int 1) (.int 1 n') (by simp [H.Val.fits, hlt])
  rw [stepTerm_br_var (I := I) (show (e₁'.insert c' (.int 1 n))[c']? = some (.int 1 n) by rw [insert_get]; simp)] at hr'
  simp only [hTRes, Option.some.injEq] at hr'
  subst hr'
  refine ⟨e₁.insert c₀ (.int 1 n'), st₁, _, .step (HStep.ok hne) hbind .nil, EnvM.ins he hc' hc, hs, rfl, ?_⟩
  rw [stepTerm_br_var (I := I) (show (e₁.insert c₀ (.int 1 n'))[c₀]? = some (.int 1 n') by rw [insert_get]; simp)]
  simp only [hTRes]
  congr 2
  rcases hc2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> simp

theorem win_neZero {keys : List Nat} {C' C : CallRel (HLang c I)} {ρ : Inj} {e₁' e₁ : HEnv} {st₁' st₁ : H.State}
    {x c₀ c' nz z : Nat} (he : EnvM keys id ρ e₁' e₁) (hs : StRel ρ st₁' st₁) (hk : x ∈ keys) (hc : c₀ ∉ keys)
    (hc' : c' ∉ keys) (h256 : ∀ v', e₁'[x]? = some v' → v'.bits = 256) :
    Win keys C' C [⟨[(c', .int 1)], .base (.isZero (.var x))⟩]
      [⟨[(c₀, .int 1)], .base (.cmp .ne (.var x) (.imm 256 0))⟩]
      (.base (.br (.var c') z nz)) (.base (.br (.var c₀) nz z)) ρ e₁' e₁ st₁' st₁ := by
  intro e₂' st₂' r' h hr'
  have hkops : KeysOps keys (HInst.base (Inst.isZero (.var x))).ops := by
    intro o ho v hv
    simp only [HInst.ops, Inst.args, List.mem_singleton] at ho
    subst ho
    simp only [Operand.ids, List.mem_singleton] at hv
    subst hv
    exact hk
  obtain ⟨vals, st₂'', e₂'', hi, hb, hr⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp) (by simp)
    (by
      rcases stepInst_isZero_shape (c := c) (I := I) e₁' st₁' (.var x) with ⟨_, _, _, heq⟩ | hst
      · exact .inl ⟨_, _, heq⟩
      · exact .inr hst) h
  obtain ⟨rfl, rfl⟩ := BOut.cont.inj (execBody_nil hr)
  have hrel := stepInst_rel c I hs he.pull (.base (.isZero (.var x)))
  rw [stepInst_pull hkops, hi] at hrel
  rcases hy : H.stepInst c I e₁ st₁ (.base (.isZero (.var x))) with vs | ex | _ | _ | _ <;> rw [hy] at hrel <;>
    simp only [IResRel] at hrel
  obtain ⟨hvs, hst₂⟩ := hrel
  rcases stepInst_isZero_shape (c := c) (I := I) e₁' st₁' (.var x) with ⟨v', hv', hsv', hq⟩ | hst
  swap
  · rw [hi] at hst; simp [stuckI] at hst
  rw [hq] at hi
  obtain ⟨rfl, rfl⟩ := IRes.ok.inj hi
  obtain ⟨hbe, -⟩ := bindVals_single_inv hb
  subst hbe
  rcases stepInst_isZero_shape (c := c) (I := I) e₁ st₁ (.var x) with ⟨v, hv, hsv, hq₀⟩ | hst
  swap
  · rw [hy] at hst; simp [stuckI] at hst
  rw [hq₀] at hy
  obtain ⟨rfl, rfl⟩ := IRes.ok.inj hy
  have hint : ∀ {a b : Nat}, ValRel ρ (.int 1 a) (.int 1 b) → a = b := fun h => by cases h; rfl
  obtain ⟨hvr, -⟩ := List.forall₂_cons.mp hvs
  have hn := hint hvr
  -- `x` has 256 bits
  have hxv' : e₁'[x]? = some v' := hv'
  obtain ⟨v₂, hv₂, hrv⟩ := he x hk v' hxv'
  have hvv : v₂ = v := by
    have : e₁[x]? = some v := hv
    rw [hv₂] at this; exact Option.some.inj this
  subst hvv
  have hbits : v₂.bits = 256 := by rw [← hrv.bits_eq]; exact h256 v' hxv'
  have hne : H.stepInst c I e₁ st₁ (.base (.cmp .ne (.var x) (.imm 256 0))) =
      .ok [.int 1 (if CmpOp.ne.eval 256 (st₁.word v₂) 0 then 1 else 0)] st₁ := by
    have hs0 : (H.Val.int 256 0).isScalar = true := rfl
    have hb0 : (H.Val.int 256 0).bits = 256 := rfl
    have hw0 : st₁.word (H.Val.int 256 0) = 0 := rfl
    simp [H.stepInst, H.evalOp, hv₂, hsv, hbits, hs0, hb0, hw0]
  have hcases : ∀ w : Nat,
      ((if (w == 0) = true then 1 else 0 : Nat) = 1 ∧ (if CmpOp.ne.eval 256 w 0 = true then 1 else 0 : Nat) = 0) ∨
      ((if (w == 0) = true then 1 else 0 : Nat) = 0 ∧ (if CmpOp.ne.eval 256 w 0 = true then 1 else 0 : Nat) = 1) := by
    intro w
    by_cases h : w = 0 <;> simp [CmpOp.eval, h]
  have hc2 := hcases (st₁.word v₂)
  generalize (if (st₁'.word v' == 0) = true then 1 else 0 : Nat) = n at hn hb h hr hr' ⊢
  generalize (if (st₁.word v₂ == 0) = true then 1 else 0 : Nat) = n₀ at hn hc2 ⊢
  generalize (if CmpOp.ne.eval 256 (st₁.word v₂) 0 = true then 1 else 0 : Nat) = n' at hne hc2 ⊢
  subst hn
  have hlt : n' < 2 := by omega
  have hbind := bindVals_single c.structs e₁ c₀ (.int 1) (.int 1 n') (by simp [H.Val.fits, hlt])
  rw [stepTerm_br_var (I := I) (show (e₁'.insert c' (.int 1 n))[c']? = some (.int 1 n) by rw [insert_get]; simp)] at hr'
  simp only [hTRes, Option.some.injEq] at hr'
  subst hr'
  refine ⟨e₁.insert c₀ (.int 1 n'), st₁, _, .step (HStep.ok hne) hbind .nil, EnvM.ins he hc' hc, hs, rfl, ?_⟩
  rw [stepTerm_br_var (I := I) (show (e₁.insert c₀ (.int 1 n'))[c₀]? = some (.int 1 n') by rw [insert_get]; simp)]
  simp only [hTRes]
  congr 2
  rcases hc2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> simp

theorem win_eqOne {keys : List Nat} {C' C : CallRel (HLang c I)} {ρ : Inj} {e₁' e₁ : HEnv} {st₁' st₁ : H.State}
    {x c₀ nz z : Nat} (he : EnvM keys id ρ e₁' e₁) (hs : StRel ρ st₁' st₁) (hk : x ∈ keys) (hc : c₀ ∉ keys)
    (hfit : ∀ v', e₁'[x]? = some v' → ∃ m, v' = .int 1 m ∧ m < 2) :
    Win keys C' C [] [⟨[(c₀, .int 1)], .base (.cmp .eq (.var x) (.imm 1 1))⟩]
      (.base (.br (.var x) nz z)) (.base (.br (.var c₀) nz z)) ρ e₁' e₁ st₁' st₁ := by
  intro e₂' st₂' r' h hr'
  obtain ⟨rfl, rfl⟩ := BOut.cont.inj (execBody_nil h).symm
  obtain ⟨v', hv', -, hr⟩ := stepTerm_br_some hr'
  have hxv' : e₁'[x]? = some v' := hv'
  obtain ⟨m, rfl, hm⟩ := hfit v' hxv'
  obtain ⟨v, hv, hrv⟩ := he x hk _ hxv'
  cases hrv
  have hne : H.stepInst c I e₁ st₁ (.base (.cmp .eq (.var x) (.imm 1 1))) =
      .ok [.int 1 (if CmpOp.eq.eval 1 m 1 then 1 else 0)] st₁ := by
    have hw1 : st₁.word (H.Val.int 1 1) = 1 := rfl
    have hwm : st₁.word (H.Val.int 1 m) = m := rfl
    simp [H.stepInst, H.evalOp, hv, H.Val.isScalar, H.Val.bits, hw1, hwm]
  have hlt : (if CmpOp.eq.eval 1 m 1 = true then 1 else 0 : Nat) < 2 := by split <;> omega
  have hbind := bindVals_single c.structs e₁ c₀ (.int 1)
    (.int 1 (if CmpOp.eq.eval 1 m 1 = true then 1 else 0)) (by simp [H.Val.fits, hlt])
  refine ⟨e₁.insert c₀ _, st₁, _, .step (HStep.ok hne) hbind .nil, EnvM.ins_right he hc, hs, hr, ?_⟩
  rw [stepTerm_br_var (I := I) (show (e₁.insert c₀ (.int 1 (if CmpOp.eq.eval 1 m 1 = true then 1 else 0)))[c₀]? =
    some (.int 1 (if CmpOp.eq.eval 1 m 1 = true then 1 else 0)) by rw [insert_get]; simp)]
  simp only [hTRes]
  congr 2
  have : m = 0 ∨ m = 1 := by omega
  rcases this with rfl | rfl <;> simp [CmpOp.eval, H.State.word, H.Val.word]

/-! ### Typed values -/

theorem word256_cases {t : Ty} (h : word256 t = true) : t = .int 256 ∨ ∃ q, t = .ptr q := by
  cases t with
  | int n =>
    by_cases hn : n = 256
    · subst hn; exact .inl rfl
    · simp [word256, hn] at h
  | ptr q => exact .inr ⟨q, rfl⟩
  | _ => simp [word256] at h

theorem bits256_of_fits {structs : List (String × List Ty)} {t : Ty} {v : H.Val} (ht : word256 t = true)
    (h : v.fitsIn structs t = true) : v.bits = 256 := by
  rcases word256_cases ht with rfl | ⟨q, rfl⟩ <;> cases v <;> simp_all [H.Val.fitsIn, H.Val.bits, Ty.fieldTys]

theorem fit1_of_fits {structs : List (String × List Ty)} {v : H.Val} (h : v.fitsIn structs (.int 1) = true) :
    ∃ m, v = .int 1 m ∧ m < 2 := by
  cases v <;> simp_all [H.Val.fitsIn, Ty.fieldTys]

theorem BlkSpec.head {ids ids' : List Nat} {decls : List (Nat × Ty)} {b' b : HBlock}
    (h : BlkSpec ids ids' decls b' b) : b'.id = b.id ∧ b'.phis = b.phis := by
  rcases h with rfl | ⟨h1, h2, -⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨h1, h2⟩

/-! ### A function -/

/-- An accepted pair of functions is a refinement: every run of `f'`, from related arguments and states, is matched by a
    run of `f` from them, whose result relates (or which is `ub` or `exhausted`). -/
theorem brcanon_funcSimAt {f f' : HFunc} (hp : f'.params = f.params) (hU : DeclUnique f')
    (hF : List.Forall₂ (BlkSpec f.ids f'.ids f'.decls) f'.blocks f.blocks) (C : CallRel (HLang c I)) :
    FuncSimAt (HLang c I) (Rel.injSub c I) C f' f := by
  let keys : List Nat := f.ids.filter fun x => f'.ids.contains x
  have hkeys : ∀ {x : Nat}, x ∈ f.ids → x ∈ f'.ids → x ∈ keys := fun hx hx' =>
    List.mem_filter.mpr ⟨hx, by simpa using hx'⟩
  have hkeys_f : ∀ {x : Nat}, x ∈ keys → x ∈ f.ids := fun hx => (List.mem_filter.mp hx).1
  have hkeys_f' : ∀ {x : Nat}, x ∈ keys → x ∈ f'.ids := fun hx => by simpa using (List.mem_filter.mp hx).2
  intro C' hC ρ args' args st' st o' hargs hst ⟨e₀', env', he₀', hp', hr'⟩
  let R : Rel (HLang c I) := Rel.injWith c I (EnvM keys id)
  let Q : (HLang c I).BState → (HLang c I).BState → Prop :=
    fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ => p' = p ∧ b' = b ∧ Typed f' c.structs e' ∧
      ∃ ρ', Inj.le ρ ρ' ∧ EnvM keys id ρ' e' e ∧ StRel ρ' st' st
  have sim : Sim (HLang c I) C' C f' f Q (R.fres ρ) := by
    rintro ⟨e', p, bi, st₁'⟩ ⟨e, p₀, bi₀, st₁⟩ n' ⟨hp₀, hid, hty, ρ₁, hle, he, hst₁⟩ h₁
    subst p₀
    subst bi₀
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, hspec⟩ := find_aligned hF hob
    have hbbmem := List.mem_of_find?_eq_some hbb
    have hobmem := List.mem_of_find?_eq_some hob
    have hkb := HFunc.blockIn hbbmem
    have hkb' := HFunc.blockIn hobmem
    obtain ⟨hidb, hphb⟩ := BlkSpec.head hspec
    have hkphi : ∀ φ ∈ bb.phis, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∈ keys := fun φ hφ q hq x hx =>
      hkeys (hkb.phiOps φ hφ q hq x hx) (hkb'.phiOps φ (hphb ▸ hφ) q hq x hx)
    have he₁'' : H.enter c.structs e' p ob = some e₁' := (enter_eq c I e' p ob).trans he₁'
    obtain ⟨e₁, hen, hrel₁⟩ := S11a.enter_sim (ren := id) hkphi (by rw [hphb, mapPhi_id_list])
      (fun φ hφ => ⟨hkeys (hkb.phiDst φ hφ) (hkb'.phiDst φ (hphb ▸ hφ)), rfl, fun k _ hk => hk⟩) he he₁''
    have he₁ : (HLang c I).enter e p bb = some e₁ := (enter_eq c I e p bb).symm.trans hen
    have hty₁ : Typed f' c.structs e₁' := hty.enter hU (fun φ hφ => decl_phi hobmem hφ) he₁''
    have hobdecl : ∀ s ∈ ob.body, ∀ d ∈ s.dsts, f'.Decl d.1 d.2 := fun s hs d hd => decl_dst hobmem hs hd
    have hinpre : ∀ (pre tl tl' : List HStmt), bb.body = pre ++ tl → ob.body = pre ++ tl' →
        ∀ s ∈ pre, KeysOps keys s.inst.ops ∧ ∀ d ∈ s.dsts, d.1 ∈ keys := fun pre tl tl' hb hb' s hs =>
      have h1 : s ∈ bb.body := by rw [hb]; exact List.mem_append_left _ hs
      have h2 : s ∈ ob.body := by rw [hb']; exact List.mem_append_left _ hs
      ⟨fun o ho x hx => hkeys (hkb.ops s h1 o ho x hx) (hkb'.ops s h2 o ho x hx),
        fun d hd => hkeys (hkb.dsts s h1 d hd) (hkb'.dsts s h2 d hd)⟩
    -- what each kind of site gives: the statements the blocks share, the tails, and the tails' windows
    have site : ob = bb ∨ ∃ (pre tl' tl : List HStmt) (t' t : HTerm), ob.body = pre ++ tl' ∧ bb.body = pre ++ tl ∧
        ob.term = t' ∧ bb.term = t ∧ (∀ s ∈ pre, KeysOps keys s.inst.ops ∧ ∀ d ∈ s.dsts, d.1 ∈ keys) ∧
        (∀ (e : HEnv) (st : H.State) (x : H.Outcome), ExecBodyO (HLang c I) C' e tl' st (.halt x) → False) ∧
        (∀ ρ₂ e₃ e₄ st₃ st₄, Typed f' c.structs e₃ → EnvM keys id ρ₂ e₃ e₄ → StRel ρ₂ st₃ st₄ →
          Win keys C' C tl' tl t' t ρ₂ e₃ e₄ st₃ st₄) := by
      rcases hspec with h | ⟨-, -, hk⟩
      · exact .inl h
      refine .inr ?_
      rcases hk with ⟨pre, c₀, c', x, y, nz, z, hb, ht, hb', ht', hc₀, hc'f⟩ |
          ⟨pre, c₀, c', x, nz, z, hb, ht, hb', ht', hc₀, hc'f, t, hl, h256⟩ |
          ⟨pre, c₀, x, nz, z, hb, ht, hb', ht', hc₀, hl⟩
      · -- `ne x y` to `eq x y`
        have hS : (⟨[(c₀, .int 1)], .base (.cmp .ne x y)⟩ : HStmt) ∈ bb.body := by rw [hb]; simp
        have hN : (⟨[(c', .int 1)], .base (.cmp .eq x y)⟩ : HStmt) ∈ ob.body := by rw [hb']; simp
        have hS' := hkb.ops _ hS
        have hN' := hkb'.ops _ hN
        simp only [HInst.ops, Inst.args] at hS' hN'
        exact ⟨pre, _, _, _, _, hb', hb, ht', ht, hinpre pre _ _ hb hb', fun e st x h => nohalt_cmp h,
          fun ρ₂ e₃ e₄ st₃ st₄ _ he hs => win_neEq he hs
            (fun o ho v hv => hkeys (hS' o ho v hv) (hN' o ho v hv))
            (fun hm => hc₀ (hkeys_f' hm)) (fun hm => hc'f (hkeys_f hm))⟩
      · -- `ne x 0` to `is_zero x`
        have hS : (⟨[(c₀, .int 1)], .base (.cmp .ne (.var x) (.imm 256 0))⟩ : HStmt) ∈ bb.body := by rw [hb]; simp
        have hN : (⟨[(c', .int 1)], .base (.isZero (.var x))⟩ : HStmt) ∈ ob.body := by rw [hb']; simp
        have hS' := hkb.ops _ hS
        have hN' := hkb'.ops _ hN
        simp only [HInst.ops, Inst.args] at hS' hN'
        have hxk : x ∈ keys := hkeys (hS' (.var x) (by simp) x (by simp [Operand.ids]))
          (hN' (.var x) (by simp) x (by simp [Operand.ids]))
        exact ⟨pre, _, _, _, _, hb', hb, ht', ht, hinpre pre _ _ hb hb', fun e st x h => nohalt_isZero h,
          fun ρ₂ e₃ e₄ st₃ st₄ hty₃ he hs => win_neZero he hs hxk
            (fun hm => hc₀ (hkeys_f' hm)) (fun hm => hc'f (hkeys_f hm))
            (fun v' hv' => bits256_of_fits h256 (hty₃ x v' hv' t (decl_of_lookup hl)))⟩
      · -- `eq x 1.i1` to `x`
        have hS : (⟨[(c₀, .int 1)], .base (.cmp .eq (.var x) (.imm 1 1))⟩ : HStmt) ∈ bb.body := by rw [hb]; simp
        have hS' := hkb.ops _ hS
        simp only [HInst.ops, Inst.args] at hS'
        have hxt := hkb'.term (.var x) (by rw [ht']; simp [HTerm.ops, Term.args]) x (by simp [Operand.ids])
        have hxk : x ∈ keys := hkeys (hS' (.var x) (by simp) x (by simp [Operand.ids])) hxt
        have hb'' : ob.body = pre ++ [] := by rw [hb', List.append_nil]
        exact ⟨pre, [], _, _, _, hb'', hb, ht', ht, hinpre pre _ [] hb hb'',
          fun e st x h => (by cases execBody_nil h),
          fun ρ₂ e₃ e₄ st₃ st₄ hty₃ he hs => win_eqOne he hs hxk (fun hm => hc₀ (hkeys_f' hm))
            (fun v' hv' => fit1_of_fits (hty₃ x v' hv' (.int 1) (decl_of_lookup hl)))⟩
    rcases hrest with ⟨x', hb', rfl⟩ | ⟨e₂', st₂', r', hb', ht', rfl⟩
    · -- the output halts in its body
      rcases site with rfl | ⟨pre, tl', tl, t', t, hbo, hbi, hto, hti, hin, hnh, hwin⟩
      · have hin : ∀ s ∈ ob.body, KeysOps keys s.inst.ops ∧ ∀ d ∈ s.dsts, d.1 ∈ keys := fun s hs =>
          ⟨fun o ho x hx => hkeys (hkb.ops s hs o ho x hx) (hkb'.ops s hs o ho x hx),
            fun d hd => hkeys (hkb.dsts s hs d hd) (hkb'.dsts s hs d hd)⟩
        obtain ⟨b, hbo, hbr⟩ := body_id_sim hC ob.body hin ρ₁ e₁' e₁ st₁' st₁ (.halt x') hrel₁ hst₁ hb'
        rcases hbr with ⟨x, rfl, hx⟩ | hbr
        · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
        cases b with
        | cont _ _ => exact hbr.elim
        | halt x => exact .inr ⟨_, .done (.bodyHalt hbb he₁ hbo), hbr⟩
      · have hb0 : ExecBodyO (HLang c I) C' e₁' (pre ++ tl') st₁' (.halt x') := by rw [← hbo]; exact hb'
        rcases ExecBodyO.split hb0 with ⟨x, hx, hpre⟩ | ⟨e₃, st₃, hpre, htl⟩
        · have hxx := BOut.halt.inj hx
          have hpre' : ExecBodyO (HLang c I) C' e₁' pre st₁' (.halt x') := by rw [hxx]; exact hpre
          obtain ⟨b, hbo', hbr⟩ := body_id_sim hC pre hin ρ₁ e₁' e₁ st₁' st₁ (.halt x') hrel₁ hst₁ hpre'
          rcases hbr with ⟨y, rfl, hy⟩ | hbr
          · have hbh : ExecBodyO (HLang c I) C e₁ bb.body st₁ (.halt y) := by
              rw [hbi]; exact ExecBodyO.append_halt hbo'
            exact .inl ⟨y, hy, .done (.bodyHalt hbb he₁ hbh)⟩
          · cases b with
            | cont _ _ => exact hbr.elim
            | halt y =>
              have hbh : ExecBodyO (HLang c I) C e₁ bb.body st₁ (.halt y) := by
                rw [hbi]; exact ExecBodyO.append_halt hbo'
              exact .inr ⟨_, .done (.bodyHalt hbb he₁ hbh), hbr⟩
        · exact (hnh _ _ _ htl).elim
    · -- the output's body runs to its end
      have hty₂ : Typed f' c.structs e₂' := Typed_exec hU ob.body hobdecl hty₁ hb'
      rcases site with rfl | ⟨pre, tl', tl, t', t, hbo, hbi, hto, hti, hin, hnh, hwin⟩
      · have hin : ∀ s ∈ ob.body, KeysOps keys s.inst.ops ∧ ∀ d ∈ s.dsts, d.1 ∈ keys := fun s hs =>
          ⟨fun o ho x hx => hkeys (hkb.ops s hs o ho x hx) (hkb'.ops s hs o ho x hx),
            fun d hd => hkeys (hkb.dsts s hs d hd) (hkb'.dsts s hs d hd)⟩
        obtain ⟨b, hbo, hbr⟩ := body_id_sim hC ob.body hin ρ₁ e₁' e₁ st₁' st₁ (.cont e₂' st₂') hrel₁ hst₁ hb'
        rcases hbr with ⟨x, rfl, hx⟩ | hbr
        · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
        cases b with
        | halt x => exact hbr.elim
        | cont e₂ st₂ =>
          obtain ⟨ρ₂, hle₂, he₂, hst₂⟩ := hbr
          have hkt : KeysOps keys ob.term.ops := fun o ho x hx =>
            hkeys (hkb.term o ho x hx) (hkb'.term o ho x hx)
          have ht'' : hTRes st₂' (H.stepTerm I e₂' st₂' (ob.term.mapOps (renOp id))) = some r' := by
            rw [HTerm.mapOps_id]; exact ht'
          obtain ⟨r, hr, hrr⟩ := S11a.term_sim hst₂ he₂ hkt ht''
          cases r' with
          | goto d' st₃' =>
            cases r with
            | goto d st₃ =>
              obtain ⟨hdd, ρ₃, hle₃, hst₃⟩ := hrr
              subst hdd
              exact .inr ⟨(e₂, some bi, d', st₃), ⟨rfl, rfl, hty₂, ρ₃,
                Inj.le_trans hle (Inj.le_trans hle₂ hle₃), he₂.mono hle₃, hst₃⟩,
                fun o ho => .next (.goto hbb he₁ hbo hr) ho⟩
            | ret _ _ => exact hrr.elim
            | halt _ => exact hrr.elim
          | ret vs' st₃' =>
            cases r with
            | ret vs st₃ =>
              obtain ⟨ρ₃, hle₃, hvs, hst₃⟩ := hrr
              exact .inr ⟨_, .done (.ret hbb he₁ hbo hr), ρ₃,
                Inj.le_trans hle (Inj.le_trans hle₂ hle₃), hvs, hst₃⟩
            | goto _ _ => exact hrr.elim
            | halt _ => exact hrr.elim
          | halt x' =>
            cases r with
            | halt x => exact .inr ⟨_, .done (.halt hbb he₁ hbo hr), hrr⟩
            | goto _ _ => exact hrr.elim
            | ret _ _ => exact hrr.elim
      · have hb0 : ExecBodyO (HLang c I) C' e₁' (pre ++ tl') st₁' (.cont e₂' st₂') := by rw [← hbo]; exact hb'
        rcases ExecBodyO.split hb0 with ⟨x, hx, -⟩ | ⟨e₃, st₃, hpre, htl⟩
        · cases hx
        obtain ⟨b, hbo', hbr⟩ := body_id_sim hC pre hin ρ₁ e₁' e₁ st₁' st₁ (.cont e₃ st₃) hrel₁ hst₁ hpre
        rcases hbr with ⟨y, rfl, hy⟩ | hbr
        · have hbh : ExecBodyO (HLang c I) C e₁ bb.body st₁ (.halt y) := by
            rw [hbi]; exact ExecBodyO.append_halt hbo'
          exact .inl ⟨y, hy, .done (.bodyHalt hbb he₁ hbh)⟩
        cases b with
        | halt y => exact hbr.elim
        | cont e₄ st₄ =>
          obtain ⟨ρ₂, hle₂, he₄, hst₄⟩ := hbr
          have hty₃ : Typed f' c.structs e₃ := Typed_exec hU pre
            (fun s hs d hd => hobdecl s (by rw [hbo]; exact List.mem_append_left _ hs) d hd) hty₁ hpre
          have ht'' : hTRes st₂' (H.stepTerm I e₂' st₂' t') = some r' := by rw [← hto]; exact ht'
          obtain ⟨e₅, st₅, d, hrun, he₅, hst₅, hr, ht⟩ := hwin ρ₂ e₃ e₄ st₃ st₄ hty₃ he₄ hst₄ e₂' st₂' r' htl ht''
          subst hr
          have hbody_in : ExecBodyO (HLang c I) C e₁ bb.body st₁ (.cont e₅ st₅) := by
            rw [hbi]; exact ExecBodyO.append hbo' hrun
          have htin : (HLang c I).term e₅ st₅ bb.term (.goto d st₅) := by
            show hTRes st₅ (H.stepTerm I e₅ st₅ bb.term) = some (.goto d st₅)
            rw [hti]; exact ht
          exact .inr ⟨(e₅, some bi, d, st₅), ⟨rfl, rfl, hty₂, ρ₂, Inj.le_trans hle hle₂, he₅, hst₅⟩,
            fun o ho => .next (.goto hbb he₁ hbody_in htin) ho⟩
  -- the entry
  have hplain : ∀ d ∈ f.params, Plain keys id d.1 := fun d hd =>
    ⟨hkeys (HFunc.param_mem hd) (HFunc.param_mem (hp ▸ hd)), rfl, fun k _ hk => hk⟩
  have hp'' : H.bindVals c.structs {} f.params args' = some env' := by rw [← hp]; exact hp'
  obtain ⟨env, hpe, henv⟩ := (EnvM.empty keys id ρ).bindVals c.structs hargs hplain hp''
  obtain ⟨e₀, hh, hid⟩ := head_aligned hF he₀'
  have hty₀ : Typed f' c.structs env' := Typed.empty.bindVals hU (fun d hd => decl_param hd) hp'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env, none, e₀.id, st) ⟨rfl, hid, hty₀, ρ, Inj.le_refl ρ, henv, hst⟩
  exact ⟨o, ⟨e₀, env, hh, hpe, ho⟩, hor⟩

/-- An accepted pair of functions is a refinement, at every call relation. -/
theorem checkFunc_sound {f f' : HFunc} (h : checkFunc f f' = true) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.injSub c I) f' f := by
  obtain ⟨-, hp, hF, hU⟩ := checkFunc_spec h
  exact fun C => brcanon_funcSimAt hp hU hF C

end sim

/-! ## Sections and objects

As `S11a`: a pass records the functions it changed, each as it stood before it, and the section before the pass is `S'.update pre`.
`secCheckUpdate S' pre` looks at the listed functions only, each against the function of its name in `S'`. -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s has its branches canonicalized. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.injSub (S'.update pre).ctx I)
    (fun _ _ => Inj.empty) (fun _ w => StRel.init w)
    (fun I _ _ hh => Rel.injSub_halt (S'.update pre).ctx I hh) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundInjSub (S'.update pre).ctx I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (fundInjSub (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when
    `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused (a diagnostic) -/

/-- The first thing that is wrong with a pair `checkFunc` refuses. -/
def diagnose (f f' : HFunc) : String :=
  if f'.name ≠ f.name then "function name"
  else if f'.params ≠ f.params then "parameters differ"
  else if f'.rets ≠ f.rets then "return types differ"
  else if f'.blocks.length ≠ f.blocks.length then "blocks differ"
  else match (f.blocks.zip f'.blocks).find? fun p => !blockOk f.ids f'.ids f'.decls p.1 p.2 with
    | some p => s!"block {p.1.id}: not the same, nor a canonicalized branch"
    | none => "a value is declared at two types"

/-- Why `checkFunc f f'` refuses the pair, `none` if it accepts it. -/
def whyFunc (f f' : HFunc) : Option String := if checkFunc f f' then none else some (diagnose f f')

/-- Why `checkUpdate h' init runtime` refuses: the section, and the first function of `pre` that `S'` does not have, or whose pair is
    refused, with the reason. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' => if decide (f' = f) then none else (whyFunc f f').map fun d => s!"{f.name}: {d}"

def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map ("init", ·)) <|> ((whySec h'.runtime runtime).map ("runtime", ·))

end Fe.Sonatina.Stage3.Place.BrCanon
