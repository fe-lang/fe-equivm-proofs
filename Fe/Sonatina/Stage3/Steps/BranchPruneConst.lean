import Fe.Sonatina.Stage3.Steps.BranchPruneConstCheck
import Fe.Sonatina.Stage3.Steps.AliasGen
import Fe.Sonatina.Stage3.Steps.ImmFold
import Fe.Sonatina.Cfg.RangeStep

/-!
# Constants decide a branch (`s3/prune`)

The constants client of the branch pruning: a value a statement computes from immediates (`ImmFold.foldOf`), or from values
already known to be constants, or by comparing a value with itself (`selfOf`), is a constant.  `Konst` lists them, `(v, w, n)`: `v` is
`.int w n` wherever it is bound.  `KOk f K` is what the proof uses of the list: every statement of `f` that defines a value of `K`
folds to its entry (`foldK`: the statement with the constants of `K` substituted for its operands, folded), and no phi or
parameter of `f` is one.  Its invariant, `ConstInv K e`, is weak: a value of `K` is unbound or holds its constant; it is kept by a
statement that runs, because the operands it reads are bound (`DefinedH`) and so constants.

The entries of the aliases are the conditions the pass decided, `c ↦ imm 1 k`, located at the statement that defines `c`
(`AliasGen.LocatedDef`): `WfD f K L` says that statement folds to `(c, 1, k)`.  `constClient` is the `AliasGen.Client` that keeps
`ConstInv` and `PointInv` along a run and gives the entries (`hidStep`).
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.ImmFold
open Fe.Sonatina.Stage3.Place.AliasGen (LocatedDef AliasPoint same_stmt mem_of_idx completes_of_idx bind_nth)

/-! ## The constants -/

/-- The constant a statement computes once the aliases `L` are substituted for its operands: from immediates (`ImmFold.foldOf`), or a
    value against itself. -/
def foldA (L : List (Nat × Operand)) (s : HStmt) : Option (Nat × Nat × Nat) :=
  (foldOf (s.mapOps (aliasOp L))).or (selfOf s)

/-- `foldA` reading aliases from a precomputed `NatMap` (`foldAM_eq`). -/
def foldAM (LM : Steps.NatMap Operand) (s : HStmt) : Option (Nat × Nat × Nat) :=
  (foldOf (s.mapOps (aliasOpM LM))).or (selfOf s)

theorem foldAM_eq (L : List (Nat × Operand)) (s : HStmt) :
    foldAM (Steps.NatMap.ofList L) s = foldA L s := by
  simp only [foldAM, foldA, aliasOpM_eq]

/-- The constant a statement computes, from immediates and the constants `K`. -/
abbrev foldK (K : Konst) (s : HStmt) : Option (Nat × Nat × Nat) := foldA K.alias s

/-- Soundness of `foldOfPure`: every constant folded by `foldOfPure` is also folded by `ImmFold.foldOf`. -/
theorem foldOfPure_sound {s : HStmt} {r : Nat × Nat × Nat} (h : foldOfPure s = some r) :
    ImmFold.foldOf s = some r := by
  rcases s with ⟨ds, i⟩
  unfold foldOfPure at h
  unfold ImmFold.foldOf
  simp only at h ⊢
  split at h
  · rename_i v ty op w a w' b
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      obtain ⟨res, hres, rfl⟩ := Option.map_eq_some_iff.mp h
      have heq : res = op.eval w a b := by
        cases op <;> simp [evalBinPure, BinOp.eval] at hres ⊢ <;> exact hres.symm
      rw [heq]
    · cases h
  · rename_i v ty op w a w' b
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte] at h ⊢
      have heq : evalCmpPure op w a b = op.eval w a b := by cases op <;> rfl
      rwa [← heq]
    · cases h
  · exact h
  · rename_i v ty op w a tb
    simp only
    have hci : intCastPure op = intCast op := by cases op <;> rfl
    have hce : evalCastPure op w a tb = op.eval w a tb := by cases op <;> rfl
    rwa [← hci, ← hce]
  · rename_i v ty op w a T
    simp only
    have hcp : ptrCastPure op = ptrCast op := by cases op <;> rfl
    rwa [← hcp]
  · cases h

/-- Soundness of `foldKPure`: every constant folded by `foldKPure` is also folded by `foldK`. -/
theorem foldKPure_sound {K : Konst} {s : HStmt} {r : Nat × Nat × Nat} (h : foldKPure K s = some r) :
    foldK K s = some r := by
  unfold foldKPure at h
  unfold foldK foldA
  cases hp : foldOfPure (s.mapOps (aliasOp K.alias)) with
  | some x =>
    rw [hp, Option.some_or] at h
    rw [foldOfPure_sound hp, Option.some_or]
    exact h
  | none =>
    rw [hp, Option.none_or] at h
    cases hf : ImmFold.foldOf (s.mapOps (aliasOp K.alias)) with
    | some x =>
      exfalso
      rcases s with ⟨ds, i⟩
      unfold selfOf at h
      simp only at h
      split at h
      · rename_i v ty op a b
        cases ha : aliasOp K.alias (.var a) <;> cases hb : aliasOp K.alias (.var b) <;>
          simp [HStmt.mapOps, HInst.mapOps, Inst.mapOps, ha, hb, ImmFold.foldOf] at hf hp
        rename_i wa xa wb xb
        simp [foldOfPure, HStmt.mapOps, HInst.mapOps, Inst.mapOps, ha, hb] at hp
        by_cases hw : wa = wb
        · subst hw; simp at hp
        · simp [hw] at hf
      · cases h
    | none => exact h

theorem selfOf_dsts {s : HStmt} {v w n : Nat} (h : selfOf s = some (v, w, n)) : ∃ ty, s.dsts = [(v, ty)] := by
  rcases s with ⟨ds, i⟩
  unfold selfOf at h
  simp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨_, rfl⟩
    · cases h
  · cases h

theorem foldA_dsts {L : List (Nat × Operand)} {s : HStmt} {v w n : Nat} (h : foldA L s = some (v, w, n)) :
    ∃ ty, s.dsts = [(v, ty)] := by
  unfold foldA at h
  cases hf : foldOf (s.mapOps (aliasOp L)) with
  | some r =>
    rw [hf] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    exact foldOf_dsts (s := s.mapOps (aliasOp L)) hf
  | none =>
    rw [hf] at h
    exact selfOf_dsts (by simpa using h)


theorem foldK_dsts {K : Konst} {s : HStmt} {v w n : Nat} (h : foldK K s = some (v, w, n)) : ∃ ty, s.dsts = [(v, ty)] :=
  foldA_dsts h

theorem selfOf_eq_none {s : HStmt} (h2 : ∀ op a b, s.inst ≠ .base (.cmp op a b)) : selfOf s = none := by
  rcases s with ⟨ds, i⟩
  unfold selfOf
  simp only at h2 ⊢
  split
  · exact absurd rfl (h2 _ _ _)
  · rfl

/-- The operations that are a fold when their operands are immediates are of one of five shapes, and a statement of any other
    shape is no constant: the substitution of operands keeps the shape. -/
theorem foldA_eq_none {L : List (Nat × Operand)} {s : HStmt} (h1 : ∀ op a b, s.inst ≠ .base (.bin op a b))
    (h2 : ∀ op a b, s.inst ≠ .base (.cmp op a b)) (h3 : ∀ a, s.inst ≠ .base (.isZero a))
    (h4 : ∀ op a ty, s.inst ≠ .base (.cast op a ty)) (h5 : ∀ ws, s.inst ≠ .base (.keccakWords ws)) :
    foldA L s = none := by
  unfold foldA
  rw [selfOf_eq_none h2]
  rcases s with ⟨ds, i⟩
  simp only at h1 h2 h3 h4 h5
  cases i with
  | base i =>
    cases i <;> first
      | exact absurd rfl (h1 _ _ _)
      | exact absurd rfl (h2 _ _ _)
      | exact absurd rfl (h3 _)
      | exact absurd rfl (h4 _ _ _)
      | exact absurd rfl (h5 _)
      | (simp only [HStmt.mapOps, HInst.mapOps, Inst.mapOps, foldOf]; rfl)
  | _ => simp only [HStmt.mapOps, HInst.mapOps, foldOf]; rfl

theorem foldK_eq_none {K : Konst} {s : HStmt} (h1 : ∀ op a b, s.inst ≠ .base (.bin op a b))
    (h2 : ∀ op a b, s.inst ≠ .base (.cmp op a b)) (h3 : ∀ a, s.inst ≠ .base (.isZero a))
    (h4 : ∀ op a ty, s.inst ≠ .base (.cast op a ty)) (h5 : ∀ ws, s.inst ≠ .base (.keccakWords ws)) : foldK K s = none :=
  foldA_eq_none h1 h2 h3 h4 h5

/-! ## What a statement that is a constant gives -/

theorem cmpEval_self (op : CmpOp) (bits x : Nat) : op.eval bits x x = selfCmp op := by
  cases op <;> simp [CmpOp.eval, selfCmp]

theorem selfOf_inst {s : HStmt} {v w n : Nat} (h : selfOf s = some (v, w, n)) :
    ∃ op x, s.inst = .base (.cmp op (.var x) (.var x)) ∧ w = 1 ∧ n = if selfCmp op then 1 else 0 := by
  rcases s with ⟨ds, i⟩
  unfold selfOf at h
  simp only at h
  split at h
  · rename_i v' ty op x y
    split at h
    · rename_i hxy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      have hx : x = y := by simpa using hxy
      subst hx
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨op, x, rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- A statement that gives values and is a constant after the aliases `L` gives it, if its operands read as the aliases say. -/
theorem hstep_foldA {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    {L : List (Nat × Operand)} {v w n : Nat} (h : HStep c I e st s (.ok vals st')) (hf : foldA L s = some (v, w, n))
    (hag : ∀ o ∈ s.inst.ops, H.evalOp e (aliasOp L o) = H.evalOp e o) : vals = [.int w n] := by
  cases h with
  | ok hi =>
    unfold foldA at hf
    cases hfo : foldOf (s.mapOps (aliasOp L)) with
    | some r =>
      rw [hfo] at hf
      simp only [Option.some_or, Option.some.injEq] at hf
      subst hf
      have hi' : H.stepInst c I e st (s.mapOps (aliasOp L)).inst = .ok vals st' := by
        show H.stepInst c I e st (s.inst.mapOps (aliasOp L)) = _
        rw [stepInst_mapOps c I st (aliasOp L) s.inst hag]
        exact hi
      exact (stepInst_fold hfo hi').1
    | none =>
      rw [hfo] at hf
      simp only [Option.none_or] at hf
      obtain ⟨op, x, hsi, rfl, rfl⟩ := selfOf_inst hf
      rw [hsi] at hi
      obtain ⟨xv, yv, hx, hy, hv⟩ := RangeH.stepInst_cmp hi
      rw [hx] at hy
      obtain rfl := Option.some.inj hy
      rw [hv, cmpEval_self]
  | alloca hs _ _ _ =>
    rw [foldA_eq_none (fun _ _ _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)
      (fun _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)
      (fun _ h => by rw [hs] at h; cases h)] at hf
    cases hf
  | objAlloc hs _ _ _ =>
    rw [foldA_eq_none (fun _ _ _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)
      (fun _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)
      (fun _ h => by rw [hs] at h; cases h)] at hf
    cases hf
  | malloc hs _ _ _ _ _ =>
    rw [foldA_eq_none (fun _ _ _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)
      (fun _ h => by rw [hs] at h; cases h) (fun _ _ _ h => by rw [hs] at h; cases h)
      (fun _ h => by rw [hs] at h; cases h)] at hf
    cases hf

theorem hstep_foldK {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    {K : Konst} {v w n : Nat} (h : HStep c I e st s (.ok vals st')) (hf : foldK K s = some (v, w, n))
    (hag : ∀ o ∈ s.inst.ops, H.evalOp e (aliasOp K.alias o) = H.evalOp e o) : vals = [.int w n] :=
  hstep_foldA h hf hag

/-! ## The invariant -/

/-- The weak invariant: a value of `K` is unbound, or holds its constant. -/
def ConstInv (K : Konst) (e : HEnv) : Prop :=
  ∀ v w n, (v, w, n) ∈ K → e[v]? = none ∨ e[v]? = some (.int w n)

/-- What the proof uses of `K`: a statement of `f` that defines a value of `K` folds to its entry; no phi and no parameter is one. -/
structure KOk (f : HFunc) (K : Konst) : Prop where
  stmt : ∀ {b : Nat} {blk : HBlock} {k : Nat} {s : HStmt} {v w n : Nat}, f.block? b = some blk → blk.body[k]? = some s →
    (v, w, n) ∈ K → v ∈ s.dsts.map (·.1) → foldK K s = some (v, w, n)
  phi : ∀ {b : Nat} {blk : HBlock} {φ : Phi} {v w n : Nat}, f.block? b = some blk → φ ∈ blk.phis → (v, w, n) ∈ K →
    φ.dst ≠ v
  param : ∀ {p : Nat × Ty} {v w n : Nat}, p ∈ f.params → (v, w, n) ∈ K → p.1 ≠ v

theorem lookup_alias {K : Konst} {u : Nat} {t : Operand} (h : K.alias.lookup u = some t) :
    ∃ w n, (u, w, n) ∈ K ∧ t = .imm w n := by
  unfold Konst.alias at h
  induction K with
  | nil => simp at h
  | cons p K ih =>
    obtain ⟨v, w, n⟩ := p
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · rename_i hvu
      have hv : u = v := by simpa using hvu
      subst hv
      exact ⟨w, n, List.mem_cons_self .., (Option.some.inj h).symm⟩
    · obtain ⟨w', n', hm, ht⟩ := ih h
      exact ⟨w', n', List.mem_cons_of_mem _ hm, ht⟩

/-- Where the operands of a statement are bound and the constants hold, they read the same through the constants. -/
theorem agree_ops {f : HFunc} {structs : List (String × List Ty)} {K : Konst} {e : HEnv} {s : HStmt}
    (hci : ConstInv K e) (hops : ∀ o ∈ s.inst.args, OperandOk f structs e o) :
    ∀ o ∈ s.inst.ops, H.evalOp e (aliasOp K.alias o) = H.evalOp e o := by
  intro o ho
  have ho' : o ∈ s.inst.args := by rw [← HInst.ops_eq_args]; exact ho
  cases o with
  | imm w n => rfl
  | var u =>
    show H.evalOp e ((K.alias.lookup u).getD (.var u)) = e[u]?
    cases hl : K.alias.lookup u with
    | none => rfl
    | some t =>
      obtain ⟨w, n, hm, rfl⟩ := lookup_alias hl
      obtain ⟨val, hval, -⟩ := hops _ ho'
      have hu : e[u]? = some val := hval
      rcases hci u w n hm with h | h
      · rw [hu] at h; cases h
      · rw [hu] at h
        obtain rfl := Option.some.inj h
        show H.evalOp e (.imm w n) = e[u]?
        rw [hu]
        rfl

/-! ## The entries and the client -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {K : Konst} {L : List (Nat × Operand)}

/-- The entries of `L`: each `v ↦ imm w n` is the constant of the statement of `f` that defines `v`. -/
def WfD (f : HFunc) (K : Konst) (L : List (Nat × Operand)) : Prop :=
  ∀ (v : Nat) (o : Operand), L.lookup v = some o → ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (w n : Nat),
    f.block? b = some blk ∧ blk.body[k]? = some s ∧ foldK K s = some (v, w, n) ∧ o = .imm w n

theorem WfD.locatedDef (hW : WfD f K L) : LocatedDef f L := fun v o hl => by
  obtain ⟨b, k, blk, s, w, n, hb, hs, hf, rfl⟩ := hW v o hl
  obtain ⟨ty, hty⟩ := foldK_dsts hf
  exact ⟨b, k, blk, s, hb, hs, by simp [hty], fun x hx => by cases hx⟩

/-- A statement that runs where the constants hold and its operands are bound gives the constant it folds to. -/
theorem vals_of_const (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State}
    {vals : List H.Val} (hpi : PointInv f c.structs b k e) (hci : ConstInv K e) (h : HStep c I e st s (.ok vals st'))
    {v w n : Nat} (hf : foldK K s = some (v, w, n)) : vals = [.int w n] :=
  hstep_foldK h hf (agree_ops hci (stmt_uses hP hb hr hs hpi))

/-- A statement that runs keeps the constants. -/
theorem constInv_step (hP : hPre f = true) (hK : KOk f K) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e e₁ : HEnv}
    {st st' : H.State} {vals : List H.Val} (hpi : PointInv f c.structs b k e) (hci : ConstInv K e)
    (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) : ConstInv K e₁ := by
  intro v w n hm
  by_cases hv : v ∈ s.dsts.map (·.1)
  · have hf := hK.stmt hb hs hm hv
    obtain ⟨ty, hty⟩ := foldK_dsts hf
    have hvals := vals_of_const hP hb hr hs hpi hci h hf
    subst hvals
    right
    rw [hty] at hbv
    exact bind_nth hbv (by simp) (j := 0) (d := (v, ty)) rfl rfl
  · rw [(bindVals_get hbv).1 v hv]
    exact hci v w n hm

/-- A call defines no constant. -/
theorem constInv_call (hK : KOk f K) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some s) {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as)) {e e₁ : HEnv}
    {vals : List H.Val} (hci : ConstInv K e) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) : ConstInv K e₁ := by
  intro v w n hm
  by_cases hv : v ∈ s.dsts.map (·.1)
  · have hf := hK.stmt hb hs hm hv
    rw [foldK_eq_none (fun op a b h => by rw [hsi] at h; cases h) (fun op a b h => by rw [hsi] at h; cases h)
      (fun a h => by rw [hsi] at h; cases h) (fun op a ty h => by rw [hsi] at h; cases h)
      (fun ws h => by rw [hsi] at h; cases h)] at hf
    cases hf
  · rw [(bindVals_get hbv).1 v hv]
    exact hci v w n hm

/-- The constants along the statements of a block: the client of the aliases. -/
def constBody (hP : hPre f = true) (hK : KOk f K) (hW : WfD f K L) : AliasGen.BodyClient f L c I where
  P b k e := PointInv f c.structs b k e ∧ ConstInv K e
  stepOk hb hr hs _ hPk hst hbv :=
    ⟨point_succ hP hb hs hPk.1 hbv, constInv_step hP hK hb hr hs hPk.1 hPk.2 hst hbv⟩
  stepCall hb hr hs _ hPk hsi hbv := ⟨point_succ hP hb hs hPk.1 hbv, constInv_call hK hb hs hsi hPk.2 hbv⟩
  hidStep hb hr hs _ hPk hst hbv := by
    refine completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v o hl j hj => ?_
    obtain ⟨ba, ka, bk, sv, w, n, hbl, hsv, hf, rfl⟩ := hW v o hl
    obtain ⟨ty, hty⟩ := foldK_dsts hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
    have hvals := vals_of_const hP hb hr hs hPk.1 hPk.2 hst hf
    subst hvals
    obtain rfl : j = 0 := by
      rw [hty] at hj
      cases j with
      | zero => rfl
      | succ j => simp at hj
    exact ⟨.int w n, rfl, rfl⟩
  hidCall hb hr hs _ _ hsi hbv := by
    refine completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v o hl j hj => ?_
    obtain ⟨ba, ka, bk, sv, w, n, hbl, hsv, hf, rfl⟩ := hW v o hl
    obtain ⟨ty, hty⟩ := foldK_dsts hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
    rw [foldK_eq_none (fun op a b h => by rw [hsi] at h; cases h) (fun op a b h => by rw [hsi] at h; cases h)
      (fun a h => by rw [hsi] at h; cases h) (fun op a ty h => by rw [hsi] at h; cases h)
      (fun ws h => by rw [hsi] at h; cases h)] at hf
    cases hf

/-- The constants along a run: the client of the aliases, with no condition on the environment. -/
def constClient (hP : hPre f = true) (hK : KOk f K) (hW : WfD f K L) : AliasGen.Client f L c I where
  toBodyClient := constBody hP hK hW
  Pb env _ _ := ConstInv K env
  zero hb hi _ hpb he := by
    refine ⟨point_zero hP hi hb (by rw [← enter_eq c I]; exact he), fun v w n hm => ?_⟩
    rw [enter_get he v (fun hv => by
      obtain ⟨φ, hφ, hφv⟩ := List.mem_map.mp hv
      exact hK.phi hb hφ hm hφv)]
    exact hpb v w n hm
  edge hb _ _ hPk _ := hPk.2
  init hb hbv := fun v w n hm => Or.inl (by
    rw [(bindVals_get hbv).1 v (fun hv => by
      obtain ⟨p, hp, hpv⟩ := List.mem_map.mp hv
      exact hK.param hp hm hpv)]
    simp)

/-- Hop A: the conditions decided as constants are replaced by them. -/
theorem constSim (hP : hPre f = true) (hK : KOk f K) (hW : WfD f K L) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f :=
  AliasGen.aliasSim_gen hP hW.locatedDef.located (hW.locatedDef.covered hP) (constClient hP hK hW)

end sim

end Fe.Sonatina.Stage3.Place.BranchPrune
