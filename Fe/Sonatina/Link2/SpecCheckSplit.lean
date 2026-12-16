import Fe.IR.Check
import Fe.Sonatina.Link2.ProgramOk.Check

/-!
Splitting `Fe.IR.Program.check` and `Fe.Link2.ProgramOk.selectorsOk` across slices of
`prog.funcs` / `prog.contract.runtime.arms`, so large contracts can verify each slice in a
separate kernel module and reassemble the original top-level theorems without blowing memory.
-/

namespace Fe.Link2.SpecCheckSplit

open Fe.IR

/-- The type-table prefix of `Fe.IR.Program.check`. -/
def checkHead (prog : Program) : CheckM Unit := do
  for (info, i) in prog.types.zipIdx do
    checkTypeInfo prog i info
  checkTypeTable prog

/-- The per-function body of `Fe.IR.Program.check`. -/
def checkFuncOne (prog : Program) (f : Func) : CheckM Unit :=
  match f.kind with
  | .intrinsic _ params result tyArgs => do
    params.forM (checkTy prog f.name); checkTy prog f.name result
    tyArgs.forM (checkTy prog f.name)
  | .body _ _ _ result body => do
    checkTy prog f.name result
    checkBody prog f.name body
    checkDefinedBeforeUse f.name body
    checkExecutable prog f body
    (BodyCtx.mk prog f.name f body).typing
    (BodyCtx.mk prog f.name f body).checkWellFormed

/-- Check a list of functions with `checkFuncOne`. -/
def checkFuncsList (prog : Program) (fs : List Func) : CheckM Unit := do
  for f in fs do
    checkFuncOne prog f

/-- The contract/entry-plan suffix of `Fe.IR.Program.check`. -/
def checkTail (prog : Program) : CheckM Unit := do
  let c := prog.contract
  c.fields.forM fun field => checkTy prog s!"field {field.name}" field.ty
  checkThat (prog.isBody c.init.func .init) fun _ => "the entry plan's init is no init body"
  checkTy prog "init" c.init.argsTy
  let fieldCount := fun (ty : TypeId) => (productFields prog ty).map (·.size)
  let entryEffects := fun (w : String) (effects : Array EntryEffect) => effects.forM fun e => do
    checkTy prog w e.ty
    match e.source with
    | .contractField f => checkThat (f < c.fields.size) fun _ => s!"{w}: no contract field {f}"
    | .rootProvider => pure ()
    | .usesParam _ => throw s!"{w}: an entry effect from a uses parameter"
  checkThat (prog.arity c.init.func == some c.init.argFields.size) fun _ =>
    s!"init takes other than {c.init.argFields.size} arguments"
  checkThat (c.init.argFields.all fun f => (fieldCount c.init.argsTy).any (f < ·)) fun _ =>
    "init: an argument field its arguments' type lacks"
  entryEffects "init" c.init.effects
  if let some d := c.init.decode then
    checkFunc prog "init" d.decode
    checkTy prog "init" d.inputTy
  if let some ty := c.runtime.rootProvider then checkTy prog "runtime" ty
  for arm in c.runtime.arms do
    checkThat (prog.isBody arm.func .recv) fun _ => s!"{arm.name} is no recv arm body"
    checkTy prog arm.name arm.argsTy
    if let some d := arm.decode then checkFunc prog arm.name d
    if let some r := arm.returnValue then checkFunc prog arm.name r
    if let some n := prog.arity arm.func then
      checkThat (n == arm.argFields.size) fun _ =>
        s!"{arm.name} takes {n} arguments, its message gives {arm.argFields.size}"
    checkThat (arm.argFields.all fun f => (fieldCount arm.argsTy).any (f < ·)) fun _ =>
      s!"{arm.name}: an argument field its message lacks"
    if let some ty := arm.retTy then checkTy prog arm.name ty
    entryEffects arm.name arm.effects

/-- Whether a `CheckM Unit` computation succeeds. -/
def isOk (x : CheckM Unit) : Bool :=
  match x with
  | .ok _ => true
  | .error _ => false

/-- Slice `[lo, hi)` of `prog.funcs` passes `checkFuncOne`. -/
def funcsSliceOk (prog : Program) (lo hi : Nat) : Bool :=
  isOk (checkFuncsList prog ((prog.funcs.toList.drop lo).take (hi - lo)))

/-- Slice `[lo, hi)` of `prog.contract.runtime.arms` passes `selectorOk`. -/
def selectorsSliceOk (prog : Program) (lo hi : Nat) : Bool :=
  ((prog.contract.runtime.arms.toList.drop lo).take (hi - lo)).all Fe.Link2.ProgramOk.selectorOk

private theorem isOk_unit_iff {x : CheckM Unit} :
    isOk x = true ↔ x = .ok () := by
  cases x with
  | error _ => simp [isOk]
  | ok u => cases u; simp [isOk]

private theorem list_slice_append {α : Type} (l : List α) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (l.drop lo).take (hi - lo) =
      (l.drop lo).take (mid - lo) ++ (l.drop mid).take (hi - mid) := by
  have hlen : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hlen, List.take_add, List.drop_drop]
  have hadd : lo + (mid - lo) = mid := by omega
  rw [hadd]

private theorem forIn_yield_append {α : Type} (f : α → CheckM Unit) (l₁ l₂ : List α) :
    (forIn (m := CheckM) (l₁ ++ l₂) () fun x _ => do f x; pure (ForInStep.yield ())) =
      ((forIn (m := CheckM) l₁ () fun x _ => do f x; pure (ForInStep.yield ())) >>= fun _ =>
        forIn (m := CheckM) l₂ () fun x _ => do f x; pure (ForInStep.yield ())) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, List.forIn_nil, pure_bind]
  | cons x xs ih =>
    simp only [List.cons_append, List.forIn_cons]
    cases hfx : f x with
    | error e => rfl
    | ok u =>
      cases u
      simp

private theorem bind_pure_unit {x : CheckM Unit} : (x >>= fun _ => pure ()) = x := by
  cases x with
  | error e => rfl
  | ok u => cases u; rfl

private theorem checkFuncsList_append (prog : Program) (l₁ l₂ : List Func) :
    checkFuncsList prog (l₁ ++ l₂) = (checkFuncsList prog l₁ >>= fun _ => checkFuncsList prog l₂) := by
  unfold checkFuncsList
  change (forIn (m := CheckM) (l₁ ++ l₂) () (fun f _ => do checkFuncOne prog f; pure (ForInStep.yield ())) >>= fun _ => pure ()) =
    ((forIn (m := CheckM) l₁ () (fun f _ => do checkFuncOne prog f; pure (ForInStep.yield ())) >>= fun _ => pure ()) >>= fun _ =>
     (forIn (m := CheckM) l₂ () (fun f _ => do checkFuncOne prog f; pure (ForInStep.yield ())) >>= fun _ => pure ()))
  simp only [bind_pure_unit]
  exact forIn_yield_append (checkFuncOne prog) l₁ l₂

theorem funcsSliceOk_combine {prog : Program} {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (ha : funcsSliceOk prog lo mid = true)
    (hb : funcsSliceOk prog mid hi = true) :
    funcsSliceOk prog lo hi = true := by
  unfold funcsSliceOk at ha hb ⊢
  rw [list_slice_append prog.funcs.toList h1 h2, checkFuncsList_append]
  rw [isOk_unit_iff] at ha hb ⊢
  rw [ha]; exact hb

private theorem check_eq_split (prog : Program) :
    prog.check = (do checkHead prog; checkFuncsList prog prog.funcs.toList; checkTail prog) := by
  unfold Program.check checkHead checkFuncsList checkTail checkFuncOne
  simp only [bind_assoc, pure_bind, Array.forIn_toList]
  congr 1; funext _
  congr 1; funext _
  congr 1
  congr 1; funext f _
  cases f.kind <;> simp only [bind_assoc]

theorem check_of_split {prog : Program} {n : Nat}
    (hn : prog.funcs.size ≤ n)
    (hh : isOk (checkHead prog) = true)
    (hf : funcsSliceOk prog 0 n = true)
    (ht : isOk (checkTail prog) = true) :
    prog.check = .ok () := by
  rw [check_eq_split]
  rw [isOk_unit_iff] at hh ht
  unfold funcsSliceOk at hf
  rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by simpa using hn), isOk_unit_iff] at hf
  change (checkHead prog >>= fun _ => checkFuncsList prog prog.funcs.toList >>= fun _ => checkTail prog) = .ok ()
  rw [hh]
  change (checkFuncsList prog prog.funcs.toList >>= fun _ => checkTail prog) = .ok ()
  rw [hf]
  exact ht

theorem selectorsSliceOk_combine {prog : Program} {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi)
    (ha : selectorsSliceOk prog lo mid = true)
    (hb : selectorsSliceOk prog mid hi = true) :
    selectorsSliceOk prog lo hi = true := by
  unfold selectorsSliceOk at ha hb ⊢
  rw [list_slice_append prog.contract.runtime.arms.toList h1 h2, List.all_append, ha, hb]
  rfl

theorem selectorsOk_of_slice {prog : Program} {n : Nat}
    (hn : prog.contract.runtime.arms.size ≤ n)
    (h : selectorsSliceOk prog 0 n = true) :
    Fe.Link2.ProgramOk.selectorsOk prog = true := by
  unfold selectorsSliceOk at h
  rw [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by simpa using hn)] at h
  exact h

end Fe.Link2.SpecCheckSplit
