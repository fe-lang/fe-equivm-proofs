import Fe.Sonatina.Stage3.Steps.EvmLegStep

/-!
# EVM legalization, tier A: aggregates over the widened struct table (`s3/s7a`)

The output's table has the members of the structs the module reaches widened (`tyIn`).  For a *stable* type (words
and pointers, whatever a pointer points to) a load, the zero and the size are the same in the two
tables; the values of an aggregate are related by `norm`, which widens the members of an aggregate
(`i1` ones too) and leaves the rest.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem foldlM_zeroOf {T' T : List (String × List Ty)} (fuel : Nat)
    (ih : ∀ t, stableTy T fuel t = true → tyIn T' T fuel t = true →
      Val.zeroOf T' fuel (legalMem t) = Val.zeroOf T fuel t) :
    ∀ (tys : List Ty), (∀ t ∈ tys, stableTy T fuel t = true) → (∀ t ∈ tys, tyIn T' T fuel t = true) →
      (tys.map legalMem).mapM (Val.zeroOf T' fuel) = tys.mapM (Val.zeroOf T fuel)
  | [], _, _ => rfl
  | t :: tys, h, hi => by
    simp only [List.map_cons, List.mapM_cons, ih t (h t (List.mem_cons_self ..)) (hi t (List.mem_cons_self ..)),
      foldlM_zeroOf fuel ih tys (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
        (fun t' ht' => hi t' (List.mem_cons_of_mem _ ht'))]

theorem zeroOf_stable {T' T : List (String × List Ty)} :
    ∀ (fuel : Nat) (t : Ty), stableTy T fuel t = true → tyIn T' T fuel t = true →
      Val.zeroOf T' fuel (legalMem t) = Val.zeroOf T fuel t := by
  intro fuel
  induction fuel with
  | zero =>
    intro t ht _
    cases t with
    | int n =>
      simp only [stableTy, beq_iff_eq] at ht
      subst ht
      simp [legalMem_int, wmem_256, Val.zeroOf]
    | ptr p => simp [legalMem, legalTy, Val.zeroOf]
    | _ => simp [stableTy] at ht
  | succ fuel ih =>
    intro t ht hi
    cases t with
    | int n =>
      simp only [stableTy, beq_iff_eq] at ht
      subst ht
      simp [legalMem_int, wmem_256, Val.zeroOf]
    | ptr p => simp [legalMem, legalTy, Val.zeroOf]
    | struct name =>
      obtain ⟨hT, hf⟩ := tyIn_struct hi
      simp only [legalMem, legalTy, Val.zeroOf, hT]
      cases hl : T.lookup name with
      | none => rfl
      | some tys =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
        rw [foldlM_zeroOf fuel ih tys (stableTy_struct ht hl) (hf tys hl)]
    | array e n =>
      simp only [legalMem_array, Val.zeroOf]
      rw [ih e (stableTy_array ht) (tyIn_array hi)]
    | _ => simp [stableTy] at ht

theorem foldlM_loadTy {T' T : List (String × List Ty)} (st : H.State) (b fuel : Nat)
    (ih : ∀ t, stableTy T fuel t = true → tyIn T' T fuel t = true → ∀ o,
      st.loadTy T' b fuel o (legalMem t) = st.loadTy T b fuel o t) :
    ∀ (tys : List Ty), (∀ t ∈ tys, stableTy T fuel t = true) → (∀ t ∈ tys, tyIn T' T fuel t = true) →
      ∀ (o : Nat) (acc : List H.Val × Nat),
      (tys.map legalMem).foldlM (fun (acc : List H.Val × Nat) t =>
        (st.loadTy T' b fuel (o + acc.2) t).bind fun x => some (acc.1 ++ [x.1], acc.2 + x.2)) acc =
      tys.foldlM (fun (acc : List H.Val × Nat) t =>
        (st.loadTy T b fuel (o + acc.2) t).bind fun x => some (acc.1 ++ [x.1], acc.2 + x.2)) acc
  | [], _, _, _, _ => rfl
  | t :: tys, h, hi, o, acc => by
    simp only [List.map_cons, List.foldlM_cons,
      ih t (h t (List.mem_cons_self ..)) (hi t (List.mem_cons_self ..))]
    cases st.loadTy T b fuel (o + acc.2) t with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      exact foldlM_loadTy st b fuel ih tys (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
        (fun t' ht' => hi t' (List.mem_cons_of_mem _ ht')) o _

theorem loadTy_stable {T' T : List (String × List Ty)} (st : H.State) (b : Nat) :
    ∀ (fuel : Nat) (t : Ty), stableTy T fuel t = true → tyIn T' T fuel t = true → ∀ o,
      st.loadTy T' b fuel o (legalMem t) = st.loadTy T b fuel o t := by
  intro fuel
  induction fuel with
  | zero =>
    intro t ht _ o
    cases t with
    | int n =>
      simp only [stableTy, beq_iff_eq] at ht
      subst ht
      simp [legalMem_int, wmem_256, H.State.loadTy]
    | ptr p => simp [legalMem, legalTy, H.State.loadTy, load_ptr st b o (legalTy p) p]
    | _ => simp [stableTy] at ht
  | succ fuel ih =>
    intro t ht hi o
    cases t with
    | int n =>
      simp only [stableTy, beq_iff_eq] at ht
      subst ht
      simp [legalMem_int, wmem_256, H.State.loadTy]
    | ptr p => simp [legalMem, legalTy, H.State.loadTy, load_ptr st b o (legalTy p) p]
    | struct name =>
      obtain ⟨hT, hf⟩ := tyIn_struct hi
      simp only [legalMem, legalTy, H.State.loadTy, Ty.fieldTys, hT]
      cases hl : T.lookup name with
      | none => rfl
      | some tys =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        rw [foldlM_loadTy st b fuel ih tys (stableTy_struct ht hl) (hf tys hl) o ([], 0)]
    | array e n =>
      simp only [legalMem_array, H.State.loadTy, Ty.fieldTys, List.map_replicate, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
      have := foldlM_loadTy st b fuel ih (List.replicate n e)
        (fun t ht' => by rw [(List.mem_replicate.mp ht').2]; exact stableTy_array ht)
        (fun t ht' => by rw [(List.mem_replicate.mp ht').2]; exact tyIn_array hi) o ([], 0)
      rw [List.map_replicate] at this
      rw [this]
    | _ => simp [stableTy] at ht

/-- A load of a stable aggregate reads the same in the two tables. -/
theorem stepInst_mload_agg {c' c : H.Ctx} {I : ExecutionEnv} {e' e : HEnv}
    {st : H.State} {a' a : Operand} {ty : Ty} (hv : Ty.value ty = false)
    (hs : stableTy c.structs sizeFuel ty = true) (hi : tyIn c'.structs c.structs sizeFuel ty = true)
    (ha : evalOp e' a' = evalOp e a) :
    H.stepInst c' I e' st (.base (.mload a' (legalTy ty))) = H.stepInst c I e st (.base (.mload a ty)) := by
  have hni : ∀ n, ty ≠ .int n := by
    intro n h
    subst h
    simp only [stableTy, beq_iff_eq] at hs
    subst hs
    simp [Ty.value, widths] at hv
  have hl : legalTy ty = legalMem ty := by
    cases ty with
    | int n => exact absurd rfl (hni n)
    | _ => rfl
  have hv' : Ty.value (legalTy ty) = false := by
    cases ty with
    | int n => exact absurd rfl (hni n)
    | ptr _ => simp [Ty.value] at hv
    | array e n => simp [Ty.value, legalTy_array]
    | _ => simp [Ty.value, legalTy]
  have hty := (hType_widen sizeFuel ty hi).1
  have hsz := (sizeOf_widen sizeFuel ty hi).1
  simp only [H.stepInst, ha, hv, hv', hty, hsz]
  cases evalOp e a with
  | none => rfl
  | some x =>
    simp only [Bool.false_eq_true, ite_false]
    cases hsz' : H.sizeOf c.structs sizeFuel ty with
    | none => rfl
    | some n =>
      simp only
      cases hr : st.range x n with
      | none => rfl
      | some r =>
        cases r with
        | «at» b o =>
          dsimp only
          rw [hl, loadTy_stable st b sizeFuel ty hs hi o]
        | empty =>
          dsimp only
          have hz := zeroOf_stable sizeFuel ty hs hi
          simp only [hl, hz]

/-- A store of an aggregate variable: the output's value is the input's widened, and has the same
    cells. -/
theorem stepInst_mstore_agg {c' c : H.Ctx} {I : ExecutionEnv} {e' e : HEnv} {st : H.State}
    {a' a y' y : Operand} {ty : Ty} (hv : Ty.value ty = false)
    (hh : Ty.hType c.structs sizeFuel ty = true) (hi : tyIn c'.structs c.structs sizeFuel ty = true)
    (ha : evalOp e' a' = evalOp e a) (hy : evalOp e' y' = (evalOp e y).map norm)
    (hfit : ∀ v, evalOp e y = some v → v.fitsIn c.structs ty = true) :
    H.stepInst c' I e' st (.base (.mstore a' y' (legalTy ty))) =
      H.stepInst c I e st (.base (.mstore a y ty)) := by
  have hv' : Ty.value (legalTy ty) = false := by
    cases ty <;> simp_all [Ty.value, legalTy, legalTy_array]
  have hty := (hType_widen sizeFuel ty hi).1
  have hsz := (sizeOf_widen sizeFuel ty hi).1
  cases hy' : evalOp e y with
  | none => simp [H.stepInst, ha, hy, hy']
  | some v =>
    have hf := hfit v hy'
    have hf' := fitsIn_norm hi hf
    simp only [H.stepInst, ha, hy, hy', Option.map_some, hv, hv', hty, hh, hf, hf', hsz, cells_norm,
      Bool.false_and, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_self, ite_true]

/-- A store of a narrow integer: the output stores the widened word at `i256`, the same cells. -/
theorem stepInst_mstore_narrow {c' c : H.Ctx} {I : ExecutionEnv} {e' e : HEnv} {st : H.State}
    {a' a y' y : Operand} {n : Nat} (hn : narrow n = true)
    (ha : evalOp e' a' = evalOp e a) (hy : evalOp e' y' = (evalOp e y).map norm)
    (hfit : ∀ v, evalOp e y = some v → v.fits (.int n) = true) :
    H.stepInst c' I e' st (.base (.mstore a' y' (legalTy (.int n)))) =
      H.stepInst c I e st (.base (.mstore a y (.int n))) := by
  have h1 : Ty.value (.int n) = true := by
    have := widths_narrow hn
    simp [Ty.value, this]
  have hw : wbits n = 256 := by simp [wbits, hn]
  have h256 : Ty.value (.int 256) = true := by decide
  cases hy' : evalOp e y with
  | none => simp [H.stepInst, ha, hy, hy']
  | some v =>
    have hf := hfit v hy'
    cases v with
    | int bits x =>
      simp only [H.Val.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
      obtain ⟨rfl, hx⟩ := hf
      have hx256 : x < 2 ^ 256 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide)
        (by simp only [narrow, Bool.or_eq_true, beq_iff_eq] at hn; omega))
      simp only [H.stepInst, ha, hy, hy', Option.map_some, legalTy, hw, h1, h256, norm,
        H.Val.fits, hx, hx256, beq_self_eq_true, decide_true, Bool.and_self, ite_true,
        H.Val.cells]
    | ptr b o =>
      simp only [H.Val.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
      simp only [narrow, Bool.or_eq_true, beq_iff_eq] at hn
      omega
    | agg fs => simp [H.Val.fits] at hf
    | cref _ g p => simp [H.Val.fits] at hf

end Fe.Sonatina.Stage3.Place.EvmLeg
