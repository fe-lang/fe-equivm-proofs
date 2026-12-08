import Fe.Sonatina.Stage3.Steps.DefFacts
import Fe.Sonatina.Stage3.Steps.FoldRules
import Fe.Sonatina.Cfg.PtrAgree
import Fe.Sonatina.Cfg.InjWFrame2

/-!
# The definitions of the pure statements (`s3/gvn` stage G2; shared with the range client, `s3/rangerel`)

`pureOne`: the instructions of `HInst.Pure` that give one value and do not read the execution environment.  `pureSpec` is the
`DefFacts.DefSpec` of the statements of one result with such an instruction: the value at a state is `stepInst`'s (`pureVal`), the same at
a later state of a run where the environment is valid (`stab`, from `H.stepInst_pure_agree`: the word of a pointer into an existing block
does not change).  A client of the alias layer at `SimInv.eqSubV` carries `DefPoint pureSpec`: wherever such a statement's result is in
scope, it holds the value of its instruction now.  GVN's client reads it to merge statements (`Gvn.lean`), the range client to read a
comparison's operand off its definition (`RangeRel.lean`).
-/

namespace Fe.Sonatina.Stage3.Place.Gvn

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec)

/-- The instructions of `HInst.Pure` that give one value and do not read the execution environment (not `clz`/`ctz`, which read
    the fork, nor `ovf` and the overflowing divisions, which give two values). -/
def pureOne : HInst → Bool
  | .base (.bin ..) | .base (.cmp ..) | .base (.isZero _) | .base (.not _) | .base (.neg _) | .base (.sat ..)
  | .base (.cast ..) | .base (.select ..) | .base (.blackBox _) | .base (.keccakWords _) | .truncNuw .. | .bswap _ => true
  | _ => false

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

/-- The statements of `pureSpec`: one result, a `pureOne` instruction. -/
def pureSupp (s : HStmt) : Bool :=
  match s.dsts with
  | [_] => pureOne s.inst
  | _ => false

theorem pureSupp_spec {s : HStmt} (h : pureSupp s = true) : (∃ t ty, s.dsts = [(t, ty)]) ∧ pureOne s.inst = true := by
  unfold pureSupp at h
  split at h
  · next d hd =>
    obtain ⟨t, ty⟩ := d
    exact ⟨⟨t, ty, hd⟩, h⟩
  · cases h

/-- The definitions of the `pureOne` statements: the value at a state is `stepInst`'s, and it is the same at a later state of a run
    where the environment is valid (`H.stepInst_pure_agree`: the word of a pointer into an existing block does not change). -/
def pureSpec (c : H.Ctx) : DefSpec c where
  supp := pureSupp
  val s e st := pureVal c e st s.inst
  Q _ := True
  single h := (pureSupp_spec h).1
  run {I e st st' s vals} h _ hs := by
    have hp := (pureSupp_spec h).2
    cases hs with
    | ok hi =>
      obtain ⟨w, hw, -⟩ := stepInst_pureOne_ok hp hi
      subst hw
      refine ⟨w, ?_, rfl⟩
      show pureVal c e st s.inst = some w
      unfold pureVal
      rw [stepInst_pureOne_env (I' := I) hp, hi]
    | alloca hs' => rw [hs'] at hp; simp [pureOne] at hp
    | objAlloc hs' => rw [hs'] at hp; simp [pureOne] at hp
    | malloc hs' => rw [hs'] at hp; simp [pureOne] at hp
  agree {s e e' st} _ hn := by
    have h := Cfg.stepInst_mapOps c default st (fun o => o) (e₁ := e') (e₂ := e) s.inst fun o ho => by
      cases o with
      | imm _ _ => rfl
      | var x => exact hn (.var x) ho x (by simp [Operand.ids])
    rw [Cfg.hinst_mapOps_id] at h
    show pureVal c e' st s.inst = pureVal c e st s.inst
    unfold pureVal
    rw [h]
  stab {s e st st₁} h hV hext := by
    show pureVal c e st₁ s.inst = pureVal c e st s.inst
    unfold pureVal
    rw [H.stepInst_pure_agree hext (pureOne_pure (pureSupp_spec h).2) (fun _ _ _ hv => evalOp_valid hV hv)
      (fun _ _ => rfl)]
    rcases H.stepInst c default e st s.inst with ⟨_ | ⟨_, _ | ⟨_, _⟩⟩, _⟩ | _ | _ | _ <;> rfl

theorem pureSpec_not_call {c : H.Ctx} {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as))
    (h : (pureSpec c).supp s = true) : False := by
  have := (pureSupp_spec h).2
  rw [hsi] at this
  simp [pureOne] at this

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

/-- `pureVal` of a `pureOne` instruction is the same at a later state of a run, where the environment is valid
    (`H.stepInst_pure_agree`: the word of a pointer into an existing block does not change). -/
theorem pureVal_stab {c : H.Ctx} {e : HEnv} {st st₁ : H.State} {i : HInst} (hp : pureOne i = true)
    (hV : EnvValid st.blocks.size e) (hext : st.Ext st₁) : pureVal c e st₁ i = pureVal c e st i := by
  unfold pureVal
  rw [H.stepInst_pure_agree hext (pureOne_pure hp) (fun _ _ _ hv => evalOp_valid hV hv) (fun _ _ => rfl)]
  rcases H.stepInst c default e st i with ⟨_ | ⟨_, _ | ⟨_, _⟩⟩, _⟩ | _ | _ | _ <;> rfl

/-- A `pureOne` instruction whose `pureVal` is `w` steps to `[w]`, keeping the state. -/
theorem stepInst_of_pureVal {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst} {w : H.Val}
    (hp : pureOne i = true) (h : pureVal c e st i = some w) : H.stepInst c I e st i = .ok [w] st := by
  unfold pureVal at h
  rw [stepInst_pureOne_env (I' := I) hp] at h
  split at h
  · rename_i w' st₁ hi
    cases h
    obtain ⟨-, -, rfl⟩ := stepInst_pureOne_ok hp hi
    exact hi
  · cases h

end Fe.Sonatina.Stage3.Place.Gvn
