import Fe.Sonatina.Cfg.PtrValidRun
import Fe.Sonatina.H.Wf

/-!
# Pure instructions agree at two states of one run

`State.Ext.word` says the word of a pointer into a block the earlier state has is the same in every later
state of a run; with `PtrValid.lean` (every pointer a run holds is into such a block) the word of every value
of an environment is stable (`ExecBodyO.word_valid`, `ExecBlocksO.word_valid` in `PtrValidRun.lean`).

`stepInst_pure_agree` is what a pass that moves a computation from one point of a run to another needs: a
pure instruction (`HInst.Pure`: arithmetic, comparisons, casts, `select`, `black_box`, `trunc_nuw`,
`evm_udivo`/`evm_sdivo`, `bswap`) run in environments that agree on its operands, at two states `st.Ext st₁`
where the operands are valid at `st`, gives the same values (and the state each started from), or the same
`ub`, `stuck` or exit.  A pure instruction reads its operands only through `evalOp` and `State.word`, and
changes no state.
-/

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina

/-- The same result in another state: an instruction that goes on goes on with the same values, in
    that state; any other result is the same. -/
def IRes.rebase : IRes → State → IRes
  | .ok vals _, st₁ => .ok vals st₁
  | r, _ => r

/-- A valid value has the same word at every later state of a run. -/
theorem word_stable {n : Nat} {st st₁ : State} (hext : st.Ext st₁) (hn : n = st.blocks.size)
    {v : Val} (hv : v.Valid n) : st₁.word v = st.word v := by
  subst hn
  exact hext.word hv.inBlocks

theorem binVal_congr {st st₁ : State} {op : BinOp} {x y : Val} (hx : st₁.word x = st.word x)
    (hy : st₁.word y = st.word y) : binVal st₁ op x y = binVal st op x y := by
  unfold binVal
  simp only [hx, hy]

theorem castVal_congr {st st₁ : State} {op : CastOp} {x : Val} {ty : Ty} (hx : st₁.word x = st.word x) :
    castVal st₁ op x ty = castVal st op x ty := by
  unfold castVal
  split
  · rfl
  · split <;> simp_all

section arms

variable {c : Ctx} {I : ExecutionEnv} {e e₁ : HEnv} {st st₁ : State}

theorem agree_bin (hext : st.Ext st₁) (op : BinOp) (a b : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hvb : ∀ v, evalOp e b = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    (hgb : evalOp e₁ b = evalOp e b)
    : stepInst c I e₁ st₁ (.base (.bin op a b)) = (stepInst c I e st (.base (.bin op a b))).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  have hwb : ∀ v, evalOp e b = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hvb v hv)
  have hbin : ∀ op' x y, evalOp e a = some x → evalOp e b = some y →
      binVal st₁ op' x y = binVal st op' x y := fun op' x y hx hy => binVal_congr (hwa x hx) (hwb y hy)
  unfold stepInst
  simp only [hga, hgb]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_cmp (hext : st.Ext st₁) (cop : CmpOp) (a b : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hvb : ∀ v, evalOp e b = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    (hgb : evalOp e₁ b = evalOp e b)
    : stepInst c I e₁ st₁ (.base (.cmp cop a b)) = (stepInst c I e st (.base (.cmp cop a b))).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  have hwb : ∀ v, evalOp e b = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hvb v hv)
  unfold stepInst
  simp only [hga, hgb]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_isZero (hext : st.Ext st₁)  (a : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    : stepInst c I e₁ st₁ (.base (.isZero a)) = (stepInst c I e st (.base (.isZero a))).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  unfold stepInst
  simp only [hga]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_not (hext : st.Ext st₁)  (a : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    : stepInst c I e₁ st₁ (.base (.not a)) = (stepInst c I e st (.base (.not a))).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  unfold stepInst
  simp only [hga]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_neg (hext : st.Ext st₁)  (a : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    : stepInst c I e₁ st₁ (.base (.neg a)) = (stepInst c I e st (.base (.neg a))).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  unfold stepInst
  simp only [hga]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_clz (hext : st.Ext st₁)  (a : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    : stepInst c I e₁ st₁ (.base (.clz a)) = (stepInst c I e st (.base (.clz a))).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  unfold stepInst
  simp only [hga]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_ctz (hext : st.Ext st₁)  (a : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    : stepInst c I e₁ st₁ (.base (.ctz a)) = (stepInst c I e st (.base (.ctz a))).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  unfold stepInst
  simp only [hga]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_ovf (hext : st.Ext st₁) (oop : OvfOp) (a b : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hvb : ∀ v, evalOp e b = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    (hgb : evalOp e₁ b = evalOp e b)
    : stepInst c I e₁ st₁ (.base (.ovf oop a b)) = (stepInst c I e st (.base (.ovf oop a b))).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  have hwb : ∀ v, evalOp e b = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hvb v hv)
  have hbin : ∀ op' x y, evalOp e a = some x → evalOp e b = some y →
      binVal st₁ op' x y = binVal st op' x y := fun op' x y hx hy => binVal_congr (hwa x hx) (hwb y hy)
  unfold stepInst
  simp only [hga, hgb]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_sat (hext : st.Ext st₁) (sop : SatOp) (ty : Ty) (a b : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hvb : ∀ v, evalOp e b = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    (hgb : evalOp e₁ b = evalOp e b)
    : stepInst c I e₁ st₁ (.base (.sat sop a b ty)) = (stepInst c I e st (.base (.sat sop a b ty))).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  have hwb : ∀ v, evalOp e b = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hvb v hv)
  unfold stepInst
  simp only [hga, hgb]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_cast (hext : st.Ext st₁) (cop : CastOp) (ty : Ty) (a : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    : stepInst c I e₁ st₁ (.base (.cast cop a ty)) = (stepInst c I e st (.base (.cast cop a ty))).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  have hcast : ∀ x, evalOp e a = some x → castVal st₁ cop x ty = castVal st cop x ty :=
    fun x hx => castVal_congr (hwa x hx)
  unfold stepInst
  simp only [hga]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_select (hext : st.Ext st₁)  (x a b : Operand)
    (hvx : ∀ v, evalOp e x = some v → v.Valid st.blocks.size)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hvb : ∀ v, evalOp e b = some v → v.Valid st.blocks.size)
    (hgx : evalOp e₁ x = evalOp e x)
    (hga : evalOp e₁ a = evalOp e a)
    (hgb : evalOp e₁ b = evalOp e b)
    : stepInst c I e₁ st₁ (.base (.select x a b)) = (stepInst c I e st (.base (.select x a b))).rebase st₁ := by
  have hwx : ∀ v, evalOp e x = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hvx v hv)
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  have hwb : ∀ v, evalOp e b = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hvb v hv)
  unfold stepInst
  simp only [hgx, hga, hgb]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_blackBox (hext : st.Ext st₁)  (a : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    : stepInst c I e₁ st₁ (.base (.blackBox a)) = (stepInst c I e st (.base (.blackBox a))).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  unfold stepInst
  simp only [hga]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_truncNuw (hext : st.Ext st₁) (ty : Ty) (a : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    : stepInst c I e₁ st₁ (.truncNuw a ty) = (stepInst c I e st (.truncNuw a ty)).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  unfold stepInst
  simp only [hga]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_divOvf (hext : st.Ext st₁) (dop : DivOvfOp) (a b : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hvb : ∀ v, evalOp e b = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    (hgb : evalOp e₁ b = evalOp e b)
    : stepInst c I e₁ st₁ (.divOvf dop a b) = (stepInst c I e st (.divOvf dop a b)).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  have hwb : ∀ v, evalOp e b = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hvb v hv)
  unfold stepInst
  simp only [hga, hgb]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_bswap (hext : st.Ext st₁)  (a : Operand)
    (hva : ∀ v, evalOp e a = some v → v.Valid st.blocks.size)
    (hga : evalOp e₁ a = evalOp e a)
    : stepInst c I e₁ st₁ (.bswap a) = (stepInst c I e st (.bswap a)).rebase st₁ := by
  have hwa : ∀ v, evalOp e a = some v → st₁.word v = st.word v :=
    fun v hv => word_stable hext rfl (hva v hv)
  unfold stepInst
  simp only [hga]
  repeat' split
  all_goals simp_all [IRes.rebase]

theorem agree_keccakWords (hext : st.Ext st₁) (ws : List Operand)
    (hv : ∀ o ∈ ws, ∀ v, evalOp e o = some v → v.Valid st.blocks.size)
    (hag : ∀ o ∈ ws, evalOp e₁ o = evalOp e o)
    : stepInst c I e₁ st₁ (.base (.keccakWords ws)) = (stepInst c I e st (.base (.keccakWords ws))).rebase st₁ := by
  have key : ∀ ws : List Operand, (∀ o ∈ ws, ∀ v, evalOp e o = some v → v.Valid st.blocks.size) →
      (∀ o ∈ ws, evalOp e₁ o = evalOp e o) → ws.mapM (evalOp e₁) = ws.mapM (evalOp e) ∧
        ∀ vs, ws.mapM (evalOp e) = some vs → vs.map st₁.uword = vs.map st.uword := by
    intro ws
    induction ws with
    | nil => simp
    | cons o ws ih =>
      intro hv hag
      obtain ⟨h1, h2⟩ := ih (fun o' ho' => hv o' (List.mem_cons_of_mem _ ho'))
        (fun o' ho' => hag o' (List.mem_cons_of_mem _ ho'))
      refine ⟨by simp only [List.mapM_cons, hag o (List.mem_cons_self ..), h1], fun vs hvs => ?_⟩
      cases ho : evalOp e o with
      | none => simp [List.mapM_cons, ho] at hvs
      | some v =>
        cases hr : ws.mapM (evalOp e) with
        | none => simp [List.mapM_cons, ho, hr] at hvs
        | some vs' =>
          simp only [List.mapM_cons, ho, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at hvs
          subst hvs
          simp only [List.map_cons, h2 vs' hr, State.uword, word_stable hext rfl (hv o (List.mem_cons_self ..) v ho)]
  obtain ⟨h1, h2⟩ := key ws hv hag
  unfold stepInst
  simp only [h1]
  split
  · next vs hvs => split <;> simp [IRes.rebase, h2 vs hvs]
  · rfl

end arms

/-- The instructions that read their operands only through their values and words and change no
    state: integer and pointer arithmetic, comparisons, casts, `select`, `black_box`,
    `trunc_nuw`, `evm_udivo`/`evm_sdivo`, `bswap` and `evm_keccak256_words`.  (`evm_*` operations, memory,
    allocation and calls are not.) -/
def HInst.Pure : HInst → Prop
  | .base (.bin ..) | .base (.cmp ..) | .base (.isZero _) | .base (.not _) | .base (.neg _)
  | .base (.clz _) | .base (.ctz _) | .base (.ovf ..) | .base (.sat ..) | .base (.cast ..)
  | .base (.select ..) | .base (.blackBox _) | .base (.keccakWords _) | .truncNuw .. | .divOvf .. | .bswap _ => True
  | _ => False

/-- A pure instruction run at two states of one run, `st.Ext st₁`, on environments that agree on its
    operands, whose values are valid at `st`, gives the same result: the same values (each with
    the state it started from), or the same `stuck`, `ub` or exit. -/
theorem stepInst_pure_agree {c : Ctx} {I : ExecutionEnv} {e e₁ : HEnv} {st st₁ : State}
    (hext : st.Ext st₁) {i : HInst} (hp : i.Pure)
    (hv : ∀ o ∈ i.args, ∀ v, evalOp e o = some v → v.Valid st.blocks.size)
    (hag : ∀ o ∈ i.args, evalOp e₁ o = evalOp e o) :
    stepInst c I e₁ st₁ i = (stepInst c I e st i).rebase st₁ := by
  cases i with
  | base i =>
    cases i with
    | bin op a b => exact agree_bin hext op a b (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (fun v h => hv b (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args])) (hag b (by simp [HInst.args, HInst.skel, Inst.args]))
    | cmp cop a b => exact agree_cmp hext cop a b (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (fun v h => hv b (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args])) (hag b (by simp [HInst.args, HInst.skel, Inst.args]))
    | isZero a => exact agree_isZero hext  a (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args]))
    | not a => exact agree_not hext  a (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args]))
    | neg a => exact agree_neg hext  a (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args]))
    | clz a => exact agree_clz hext  a (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args]))
    | ctz a => exact agree_ctz hext  a (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args]))
    | ovf oop a b => exact agree_ovf hext oop a b (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (fun v h => hv b (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args])) (hag b (by simp [HInst.args, HInst.skel, Inst.args]))
    | sat sop a b ty => exact agree_sat hext sop ty a b (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (fun v h => hv b (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args])) (hag b (by simp [HInst.args, HInst.skel, Inst.args]))
    | cast cop a ty => exact agree_cast hext cop ty a (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args]))
    | select x a b => exact agree_select hext  x a b (fun v h => hv x (by simp [HInst.args, HInst.skel, Inst.args]) v h) (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (fun v h => hv b (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag x (by simp [HInst.args, HInst.skel, Inst.args])) (hag a (by simp [HInst.args, HInst.skel, Inst.args])) (hag b (by simp [HInst.args, HInst.skel, Inst.args]))
    | evm eop args => exact hp.elim
    | mload a ty => exact hp.elim
    | mstore a v ty => exact hp.elim
    | memzero d l => exact hp.elim
    | malloc a => exact hp.elim
    | alloca ty => exact hp.elim
    | symAddr s => exact hp.elim
    | symSize s => exact hp.elim
    | funcPtr s => exact hp.elim
    | blackBox a => exact agree_blackBox hext  a (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args]))
    | insertValue a i v => exact hp.elim
    | extractValue a i => exact hp.elim
    | keccakWords ws => exact agree_keccakWords hext ws (fun o ho v h => hv o (by simpa [HInst.args, HInst.skel, Inst.args] using ho) v h) (fun o ho => hag o (by simpa [HInst.args, HInst.skel, Inst.args] using ho))
    | call g args => exact hp.elim
  | gep baseTy base idxs => exact hp.elim
  | mloadBytes a l => exact hp.elim
  | truncNuw a ty => exact agree_truncNuw hext ty a (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args]))
  | aggMake ty args => exact hp.elim
  | extractConst a k => exact hp.elim
  | enumMake name variant args => exact hp.elim
  | enumTag a => exact hp.elim
  | enumIsVariant a variant => exact hp.elim
  | enumAssertVariant a variant => exact hp.elim
  | enumExtract a variant idx => exact hp.elim
  | enumGetTag name obj => exact hp.elim
  | enumAssertVariantRef name obj variant => exact hp.elim
  | enumProj name obj variant idx => exact hp.elim
  | divOvf dop a b => exact agree_divOvf hext dop a b (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (fun v h => hv b (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args])) (hag b (by simp [HInst.args, HInst.skel, Inst.args]))
  | bswap a => exact agree_bswap hext  a (fun v h => hv a (by simp [HInst.args, HInst.skel, Inst.args]) v h) (hag a (by simp [HInst.args, HInst.skel, Inst.args]))
  | objAlloc ty => exact hp.elim
  | objProj baseTy base idxs => exact hp.elim
  | objIndex baseTy base idx => exact hp.elim
  | objLoad ty obj => exact hp.elim
  | objMaterializeStack ty obj => exact hp.elim
  | objStore ty obj val => exact hp.elim
  | objStoreV ty obj val => exact hp.elim
  | constRef ty g => exact hp.elim
  | constProj baseTy base idxs => exact hp.elim
  | constIndex baseTy base idx => exact hp.elim
  | constLoad ty ref => exact hp.elim

end Fe.Sonatina.H
