import Fe.Sonatina.Stage3.Steps.DefFacts
import Fe.Sonatina.Stage3.Steps.FoldRules
import Fe.Sonatina.Cfg.PtrAgree
import Fe.Sonatina.Cfg.InjWFrame2

/-!
# The definitions of the pure statements (`s3/gvn` stage G2; shared with the range client, `s3/rangerel`)

`pureOne`: the instructions of `HInst.Pure` that give one value and do not read the execution environment.  `aggOne`: `agg.make` and
`extract_value` with an immediate index, whose value is a function of their operands' values and the context's struct types alone (the
module before `obj_lower`, `s4/passes/DIAG-MODVALUE.md`, GV-AGG).  `pureCls` is the two together: the instructions GVN numbers
(`Gvn.lean`, `GvnPrune.lean`).  `pureOne` is not widened: LICM reads it.

`pureSpec` is the `DefFacts.DefSpec` of the statements of one result with a `pureCls` instruction: the value at a state is `stepInst`'s
(`pureVal`), the same at a later state of a run where the environment is valid (`stab`, from `H.stepInst_pure_agree`: the word of a
pointer into an existing block does not change; an `aggOne` instruction reads no state, `stepInst_aggOne_rebase`).  A client of the alias
layer at `SimInv.eqSubV` carries `DefPoint pureSpec`: wherever such a statement's result is in scope, it holds the value of its
instruction now.  GVN's client reads it to merge statements (`Gvn.lean`), the range client to read a comparison's operand off its
definition (`RangeRel.lean`); a client that reads only `pureOne` definitions carries the `aggOne` facts along unread.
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

/-- `agg.make` and `extract_value` with an immediate index: one value, a function of the operands' values and the context's struct types
    (`H.stepInst`), so neither the state nor the execution environment. -/
def aggOne : HInst → Bool
  | .aggMake .. | .extractConst .. => true
  | _ => false

/-- The instructions GVN numbers: `pureOne` and `aggOne`. -/
def pureCls (i : HInst) : Bool := pureOne i || aggOne i

/-- An `aggOne` instruction reads no state: at another state it gives the same result, its values with that state. -/
theorem stepInst_aggOne_rebase {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {i : HInst} (h : aggOne i = true) :
    H.stepInst c I e st₁ i = (H.stepInst c I e st i).rebase st₁ := by
  cases i <;> simp only [aggOne, reduceCtorEq] at h <;> simp only [H.stepInst] <;> (repeat' split) <;> rfl

/-- `stepInst` of a `pureCls` instruction does not read the execution environment. -/
theorem stepInst_pureCls_env {c : H.Ctx} {I I' : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst}
    (h : pureCls i = true) : H.stepInst c I e st i = H.stepInst c I' e st i := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact stepInst_pureOne_env h
  · cases i <;> simp only [aggOne, reduceCtorEq] at h <;> rfl

/-- A `pureCls` instruction that goes on gives one value and keeps the state. -/
theorem stepInst_pureCls_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {i : HInst} {vals : List H.Val}
    (h : pureCls i = true) (hi : H.stepInst c I e st i = .ok vals st') : ∃ w, vals = [w] ∧ st' = st := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact stepInst_pureOne_ok h hi
  · cases i <;> simp only [aggOne, reduceCtorEq] at h <;> simp only [H.stepInst] at hi <;> (repeat' split at hi) <;>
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
  | [_] => pureOne s.inst || aggOne s.inst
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
  rcases Bool.or_eq_true_iff.mp hp with hp | hp
  · rw [H.stepInst_pure_agree hext (pureOne_pure hp) (fun _ _ _ hv => evalOp_valid hV hv) (fun _ _ => rfl)]
    rcases H.stepInst c default e st i with ⟨_ | ⟨_, _ | ⟨_, _⟩⟩, _⟩ | _ | _ | _ <;> rfl
  · rw [stepInst_aggOne_rebase (st := st) hp]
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
    | alloca hs' => rw [hs'] at hp; simp [pureCls, pureOne, aggOne] at hp
    | objAlloc hs' => rw [hs'] at hp; simp [pureCls, pureOne, aggOne] at hp
    | malloc hs' => rw [hs'] at hp; simp [pureCls, pureOne, aggOne] at hp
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
  simp [pureCls, pureOne, aggOne] at this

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

end Fe.Sonatina.Stage3.Place.Gvn
