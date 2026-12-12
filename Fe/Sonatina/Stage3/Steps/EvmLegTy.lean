import Fe.Sonatina.Cfg.DefinedH
import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.H.StepSyntax
import Fe.Sonatina.Stage3.Steps.EvmLeg

/-!
# EVM legalization: the types and values after the pass (`s3/s7a`, tier A)

The output runs in a context `c'` whose struct table `T'` has the fields widened (`legalMem`) of
every struct type the module's values reach (`nameOk`, `tyIn`, `gepIn`); the pass leaves a struct
type that no value reaches as it was.  Sizes, offsets, the types H holds and their zeros read
through the widening unchanged, and a value fits the widened type as it fits the original
(`fitsIn_normM`).  `norm` widens a value as its declared type is: a scalar to `wbits`, an
aggregate's members to `wmem`.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

mutual
/-- A member of an aggregate after the pass: an integer widened to a word (an `i1` too). -/
def normM : H.Val → H.Val
  | .int n x => .int (wmem n) x
  | .ptr b o => .ptr b o
  | .cref t g p => .cref t g p
  | .agg fs => .agg (normMs fs)

def normMs : List H.Val → List H.Val
  | [] => []
  | v :: vs => normM v :: normMs vs
end

/-- A value after the pass: a scalar's width as `wbits`, an aggregate's members as `normM`. -/
def norm : H.Val → H.Val
  | .int n x => .int (wbits n) x
  | .ptr b o => .ptr b o
  | .cref t g p => .cref t g p
  | .agg fs => .agg (normMs fs)

theorem normMs_eq_map : ∀ fs : List H.Val, normMs fs = fs.map normM
  | [] => rfl
  | v :: vs => by simp [normMs, normMs_eq_map vs]

theorem legalTy_array (e : Ty) (n : Nat) : legalTy (.array e n) = .array (legalMem e) n := by
  cases e <;> rfl

theorem legalMem_int (n : Nat) : legalMem (.int n) = .int (wmem n) := rfl

theorem legalMem_array (e : Ty) (n : Nat) : legalMem (.array e n) = .array (legalMem e) n :=
  legalTy_array e n

/-! ## Which struct types are touched -/

variable {T' T : List (String × List Ty)}

theorem tyIn_struct {f : Nat} {n : String} (h : tyIn T' T (f + 1) (.struct n) = true) :
    T'.lookup n = (T.lookup n).map (·.map legalMem) ∧
      ∀ fs, T.lookup n = some fs → ∀ t ∈ fs, tyIn T' T f t = true := by
  simp only [tyIn, Bool.and_eq_true, nameOk, decide_eq_true_eq] at h
  refine ⟨h.1, fun fs hl t ht => ?_⟩
  have := h.2
  simp only [hl] at this
  exact List.all_eq_true.mp this t ht

theorem tyIn_array {f : Nat} {e : Ty} {n : Nat} (h : tyIn T' T (f + 1) (.array e n) = true) :
    tyIn T' T f e = true := by
  simpa [tyIn] using h

/-- A type the pass touches is no enum (the enums are lowered before it, as the objects). -/
theorem tyIn_ne_enum {f : Nat} {t : Ty} (h : tyIn T' T f t = true) : ∀ n, t ≠ .enum n := by
  intro n he; subst he; simp [tyIn] at h

theorem legalMem_ne_enum {t : Ty} (h : ∀ n, t ≠ .enum n) : ∀ n, legalMem t ≠ .enum n := by
  intro n he
  cases t with
  | enum m => exact h m rfl
  | array e k => rw [legalMem_array] at he; cases he
  | int _ => rw [legalMem_int] at he; cases he
  | ptr _ | struct _ | unit | objRef _ | constRef _ => simp [legalMem, legalTy] at he

theorem tyIn_mono : ∀ (f : Nat) (t : Ty), tyIn T' T f t = true → tyIn T' T (f + 1) t = true
  | 0, t, h => by cases t <;> simp [tyIn] at h ⊢
  | f + 1, t, h => by
    cases t with
    | struct n =>
      obtain ⟨hn, hf⟩ := tyIn_struct h
      simp only [tyIn, Bool.and_eq_true, nameOk, decide_eq_true_eq]
      refine ⟨hn, ?_⟩
      cases hl : T.lookup n with
      | none => rfl
      | some fs => exact List.all_eq_true.mpr fun t ht => tyIn_mono f t (hf fs hl t ht)
    | array e n => simpa [tyIn] using tyIn_mono f e (tyIn_array h)
    | objRef e => simp [tyIn] at h
    | enum e => simp [tyIn] at h
    | _ => simp [tyIn]

theorem tyIn_le {f g : Nat} (hfg : f ≤ g) {t : Ty} (h : tyIn T' T f t = true) :
    tyIn T' T g t = true := by
  induction hfg with
  | refl => exact h
  | step _ ih => exact tyIn_mono _ _ ih

/-! ## Sizes, offsets and types -/

theorem widths_narrow {n : Nat} (h : narrow n = true) : n ∈ widths := by
  simp only [narrow, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h | h) | h) | h) | h <;> subst h <;> decide

theorem widths_nm {n : Nat} (h : (narrow n || n == 1) = true) : n ∈ widths := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact widths_narrow h
  · subst h; decide

theorem wmem_256 : wmem 256 = 256 := by decide

@[simp] theorem widths_wbits (n : Nat) : wbits n ∈ widths ↔ n ∈ widths := by
  by_cases h : narrow n = true
  · rw [wbits, if_pos h]; exact ⟨fun _ => widths_narrow h, fun _ => by decide⟩
  · rw [wbits, if_neg h]

@[simp] theorem widths_wmem (n : Nat) : wmem n ∈ widths ↔ n ∈ widths := by
  by_cases h : (narrow n || n == 1) = true
  · rw [wmem, if_pos h]; exact ⟨fun _ => widths_nm h, fun _ => by decide⟩
  · rw [wmem, if_neg h]

theorem le_wmem (n : Nat) : n ≤ wmem n := by
  unfold wmem
  split
  · next h =>
    simp only [Bool.or_eq_true, narrow, beq_iff_eq] at h
    omega
  · exact le_refl n

theorem foldlM_sizeOf_widen (fuel : Nat)
    (ih : ∀ t, tyIn T' T fuel t = true → H.sizeOf T' fuel (legalMem t) = H.sizeOf T fuel t) :
    ∀ (fs : List Ty), (∀ t ∈ fs, tyIn T' T fuel t = true) → ∀ acc : Nat,
      (fs.map legalMem).foldlM (fun acc t => (fun x => acc + x) <$> H.sizeOf T' fuel t) acc =
        fs.foldlM (fun acc t => (fun x => acc + x) <$> H.sizeOf T fuel t) acc
  | [], _, _ => rfl
  | t :: fs, h, acc => by
    simp only [List.map_cons, List.foldlM_cons, ih t (h t (List.mem_cons_self ..))]
    cases H.sizeOf T fuel t with
    | none => rfl
    | some n =>
      simp only [Functor.map, Option.map_some, Option.bind_some]
      exact foldlM_sizeOf_widen fuel ih fs (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) _

theorem sizeOf_widen :
    ∀ (fuel : Nat) (t : Ty), tyIn T' T fuel t = true →
      H.sizeOf T' fuel (legalTy t) = H.sizeOf T fuel t ∧
        H.sizeOf T' fuel (legalMem t) = H.sizeOf T fuel t := by
  intro fuel
  induction fuel with
  | zero =>
    intro t _
    have key : ∀ t, H.sizeOf T' 0 (legalTy t) = H.sizeOf T 0 t := by
      intro t
      cases t <;> simp [legalTy, legalTy_array, H.sizeOf]
    refine ⟨key t, ?_⟩
    cases t with
    | int n => simp [legalMem, H.sizeOf]
    | _ => exact key _
  | succ fuel ih =>
    intro t ht
    have key : H.sizeOf T' (fuel + 1) (legalTy t) = H.sizeOf T (fuel + 1) t := by
      cases t with
      | int n => simp [legalTy, H.sizeOf]
      | ptr e => simp [legalTy, H.sizeOf]
      | array e n => simp only [legalTy_array, H.sizeOf, (ih e (tyIn_array ht)).2]
      | struct name =>
        obtain ⟨hT, hf⟩ := tyIn_struct ht
        simp only [legalTy, H.sizeOf, hT]
        cases hl : T.lookup name with
        | none => rfl
        | some fs =>
          simp only [Option.map_some]
          show List.foldlM _ 0 (fs.map legalMem) = List.foldlM _ 0 fs
          exact foldlM_sizeOf_widen fuel (fun t' h' => (ih t' h').2) fs (hf fs hl) 0
      | enum _ => simp [tyIn] at ht
      | _ => simp [legalTy, H.sizeOf]
    refine ⟨key, ?_⟩
    cases t with
    | int n => simp [legalMem, H.sizeOf]
    | _ => exact key

theorem all_hType_widen (fuel : Nat)
    (ih : ∀ t, tyIn T' T fuel t = true → Ty.hType T' fuel (legalMem t) = Ty.hType T fuel t) :
    ∀ (fs : List Ty), (∀ t ∈ fs, tyIn T' T fuel t = true) →
      (fs.map legalMem).all (Ty.hType T' fuel) = fs.all (Ty.hType T fuel)
  | [], _ => rfl
  | t :: fs, h => by
    simp only [List.map_cons, List.all_cons, ih t (h t (List.mem_cons_self ..)),
      all_hType_widen fuel ih fs (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]

theorem hType_widen :
    ∀ (fuel : Nat) (t : Ty), tyIn T' T fuel t = true →
      Ty.hType T' fuel (legalTy t) = Ty.hType T fuel t ∧
        Ty.hType T' fuel (legalMem t) = Ty.hType T fuel t := by
  intro fuel
  induction fuel with
  | zero =>
    intro t _
    have key : ∀ t, Ty.hType T' 0 (legalTy t) = Ty.hType T 0 t := by
      intro t
      cases t <;> simp [legalTy, legalTy_array, Ty.hType, widths_wbits]
    refine ⟨key t, ?_⟩
    cases t with
    | int n => simp [legalMem, Ty.hType, widths_wmem]
    | _ => exact key _
  | succ fuel ih =>
    intro t ht
    have key : Ty.hType T' (fuel + 1) (legalTy t) = Ty.hType T (fuel + 1) t := by
      cases t with
      | int n => simp [legalTy, Ty.hType, widths_wbits]
      | ptr e => simp [legalTy, Ty.hType]
      | array e n => simp only [legalTy_array, Ty.hType, (ih e (tyIn_array ht)).2]
      | struct name =>
        obtain ⟨hT, hf⟩ := tyIn_struct ht
        simp only [legalTy, Ty.hType, hT]
        cases hl : T.lookup name with
        | none => rfl
        | some fs =>
          simp only [Option.map_some]
          exact all_hType_widen fuel (fun t' h' => (ih t' h').2) fs (hf fs hl)
      | _ => simp [legalTy, Ty.hType]
    refine ⟨key, ?_⟩
    cases t with
    | int n => simp [legalMem, Ty.hType, widths_wmem]
    | _ => exact key

theorem fieldTys_widen {t : Ty} {f : Nat} (ht : tyIn T' T (f + 1) t = true) :
    Ty.fieldTys T' (legalTy t) = (Ty.fieldTys T t).map (·.map legalMem) ∧
      Ty.fieldTys T' (legalMem t) = (Ty.fieldTys T t).map (·.map legalMem) := by
  have key : Ty.fieldTys T' (legalTy t) = (Ty.fieldTys T t).map (·.map legalMem) := by
    cases t with
    | array e n => simp [legalTy_array, Ty.fieldTys, List.map_replicate]
    | struct name => simp [legalTy, Ty.fieldTys, (tyIn_struct ht).1]
    | _ => simp [legalTy, Ty.fieldTys]
  refine ⟨key, ?_⟩
  cases t with
  | int n => simp [legalMem, Ty.fieldTys]
  | _ => exact key

theorem gepOffset_mem_ty (w : H.Val → Nat) (is : List H.Val) (e : Ty) :
    H.gepOffset T' w (legalMem e) is = H.gepOffset T' w (legalTy e) is := by
  cases e with
  | int n => cases is <;> simp [legalMem, legalTy, H.gepOffset]
  | _ => rfl

theorem foldlM_sizeOf_mem {T' T : List (String × List Ty)}
    (ih : ∀ t, tyIn T' T sizeFuel t = true →
      H.sizeOf T' sizeFuel (legalMem t) = H.sizeOf T sizeFuel t) :
    ∀ (fs : List Ty), (∀ t ∈ fs, tyIn T' T sizeFuel t = true) → ∀ acc : Nat,
      fs.foldlM (fun acc t => (fun x => acc + x) <$> H.sizeOf T' sizeFuel (legalMem t)) acc =
        fs.foldlM (fun acc t => (fun x => acc + x) <$> H.sizeOf T sizeFuel t) acc
  | [], _, _ => rfl
  | t :: fs, h, acc => by
    simp only [List.foldlM_cons, ih t (h t (List.mem_cons_self ..))]
    cases H.sizeOf T sizeFuel t with
    | none => rfl
    | some n =>
      simp only [Functor.map, Option.map_some, Option.bind_some]
      exact foldlM_sizeOf_mem ih fs (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) _

/-- A `gep`'s offset over the widened table is the input's, along a path of touched struct types. -/
theorem gepOffset_widen (w : H.Val → Nat) (hw : ∀ n k, w (.int n k) = k) (e : HEnv) :
    ∀ (ops : List Operand) (t : Ty) (is : List H.Val), ops.mapM (evalOp e) = some is →
      gepIn T' T t ops = true →
      H.gepOffset T' w (legalTy t) is = H.gepOffset T w t is
  | [], t, is, hm, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    simp [H.gepOffset]
  | o :: rest, t, is, hm, hg => by
    simp only [List.mapM_cons] at hm
    cases ho : evalOp e o with
    | none => simp [ho] at hm
    | some i =>
      cases hr : rest.mapM (evalOp e) with
      | none => simp [ho, hr] at hm
      | some is' =>
        simp [ho, hr] at hm
        subst hm
        cases t with
        | ptr elem =>
          simp only [gepIn, Bool.and_eq_true] at hg
          simp only [legalTy, H.gepOffset, (sizeOf_widen sizeFuel elem hg.1).1,
            gepOffset_widen w hw e rest elem is' hr hg.2]
        | array elem n =>
          simp only [gepIn, Bool.and_eq_true] at hg
          simp only [legalTy_array, H.gepOffset, (sizeOf_widen sizeFuel elem hg.1).2,
            gepOffset_mem_ty, gepOffset_widen w hw e rest elem is' hr hg.2]
        | struct name =>
          cases o with
          | var x => simp [gepIn] at hg
          | imm m k =>
            simp only [evalOp, Option.some.injEq] at ho
            subst ho
            simp only [gepIn, Bool.and_eq_true, nameOk, decide_eq_true_eq] at hg
            obtain ⟨hT, hg2⟩ := hg
            simp only [legalTy, H.gepOffset, hT, hw]
            cases hl : T.lookup name with
            | none => rfl
            | some fs =>
              simp only [hl, Bool.and_eq_true] at hg2
              simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, List.getElem?_map]
              cases hf' : fs[k]? with
              | none => simp
              | some f =>
                simp only [hf', Option.map_some, Option.bind_some] at hg2 ⊢
                simp only [← List.map_take, List.foldlM_map]
                have hfm : ∀ t' ∈ fs, tyIn T' T sizeFuel t' = true := List.all_eq_true.mp hg2.1
                rw [foldlM_sizeOf_mem (fun t' h' => (sizeOf_widen sizeFuel t' h').2) (fs.take k)
                  (fun t' ht' => hfm t' (List.mem_of_mem_take ht')) 0, gepOffset_mem_ty,
                  gepOffset_widen w hw e rest f is' hr hg2.2]
        | int n => simp [legalTy, H.gepOffset]
        | _ => simp [legalTy, H.gepOffset]

theorem foldlM_zeroOf_widen (fuel : Nat)
    (ih : ∀ t, tyIn T' T fuel t = true →
      Val.zeroOf T' fuel (legalMem t) = (Val.zeroOf T fuel t).map normM) :
    ∀ fs : List Ty, (∀ t ∈ fs, tyIn T' T fuel t = true) →
      (fs.map legalMem).mapM (Val.zeroOf T' fuel) =
        (fs.mapM (Val.zeroOf T fuel)).map (List.map normM)
  | [], _ => rfl
  | t :: fs, h => by
    simp only [List.map_cons, List.mapM_cons, ih t (h t (List.mem_cons_self ..)),
      foldlM_zeroOf_widen fuel ih fs (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
    cases Val.zeroOf T fuel t <;> cases fs.mapM (Val.zeroOf T fuel) <;> simp

theorem zeroOf_widen :
    ∀ (fuel : Nat) (t : Ty), tyIn T' T fuel t = true →
      Val.zeroOf T' fuel (legalMem t) = (Val.zeroOf T fuel t).map normM := by
  intro fuel
  induction fuel with
  | zero =>
    intro t ht
    cases t with
    | int n =>
      rw [legalMem_int]
      by_cases h : n ∈ widths
      · simp [Val.zeroOf, h, normM]
      · simp [Val.zeroOf, h]
    | ptr e => simp [legalMem, legalTy, Val.zeroOf, normM, wmem_256]
    | array e n => rw [legalMem_array]; simp [Val.zeroOf]
    | _ => first | (simp [legalMem, legalTy, Val.zeroOf]; done) | simp [tyIn] at ht
  | succ fuel ih =>
    intro t ht
    cases t with
    | int n =>
      rw [legalMem_int]
      by_cases h : n ∈ widths
      · simp [Val.zeroOf, h, normM]
      · simp [Val.zeroOf, h]
    | ptr e => simp [legalMem, legalTy, Val.zeroOf, normM, wmem_256]
    | array e n =>
      rw [legalMem_array]
      simp only [Val.zeroOf, ih e (tyIn_array ht), Option.bind_eq_bind]
      cases hz : Val.zeroOf T fuel e with
      | none => simp
      | some z => simp [normM, normMs_eq_map, List.map_replicate]
    | struct name =>
      obtain ⟨hT, hf⟩ := tyIn_struct ht
      simp only [legalMem, legalTy, Val.zeroOf, hT]
      cases hl : T.lookup name with
      | none => rfl
      | some fs =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some,
          foldlM_zeroOf_widen fuel ih fs (hf fs hl)]
        cases fs.mapM (Val.zeroOf T fuel) <;> simp [normM, normMs_eq_map]
    | _ => first | (simp [legalMem, legalTy, Val.zeroOf]; done) | simp [tyIn] at ht

/-! ## Values -/

theorem normM_isScalar (v : H.Val) : (normM v).isScalar = v.isScalar := by cases v <;> rfl

theorem norm_isScalar (v : H.Val) : (norm v).isScalar = v.isScalar := by cases v <;> rfl

theorem normM_word (addr : Nat → Nat) (v : H.Val) : (normM v).word addr = v.word addr := by
  cases v <;> simp [normM, H.Val.word]

theorem norm_word (addr : Nat → Nat) (v : H.Val) : (norm v).word addr = v.word addr := by
  cases v <;> simp [norm, H.Val.word]

mutual
theorem cells_normM : ∀ v : H.Val, (normM v).cells = v.cells
  | .int _ _ => rfl
  | .ptr _ _ => rfl
  | .cref _ _ _ => rfl
  | .agg fs => by simp only [normM, H.Val.cells]; exact cellsAll_normMs fs

theorem cellsAll_normMs : ∀ fs : List H.Val, H.Val.cellsAll (normMs fs) = H.Val.cellsAll fs
  | [] => rfl
  | v :: vs => by simp only [normMs, H.Val.cellsAll, cells_normM v, cellsAll_normMs vs]
end

theorem cells_norm (v : H.Val) : (norm v).cells = v.cells := by
  cases v with
  | agg fs => simp only [norm, H.Val.cells]; exact cellsAll_normMs fs
  | _ => rfl

mutual
theorem fitsIn_normM :
    ∀ (v : H.Val) (t : Ty) (fuel : Nat), tyIn T' T fuel t = true → v.fitsIn T t = true →
      (normM v).fitsIn T' (legalMem t) = true
  | .int bits x, t, fuel, ht, h => by
    cases t with
    | int n =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hx⟩ := h
      simp only [normM, legalMem_int, H.Val.fitsIn, beq_self_eq_true, Bool.true_and,
        decide_eq_true_eq]
      exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (le_wmem _))
    | ptr p =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hx⟩ := h
      simpa [normM, legalMem, legalTy, H.Val.fitsIn, wmem_256] using hx
    | _ => first | (simp [H.Val.fitsIn] at h; done) | simp [tyIn] at ht
  | .ptr b o, t, fuel, ht, h => by
    cases t with
    | int n =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hx⟩ := h
      simpa [normM, legalMem_int, H.Val.fitsIn, wmem_256] using hx
    | ptr p => simpa [normM, legalMem, legalTy, H.Val.fitsIn] using h
    | _ => first | (simp [H.Val.fitsIn] at h; done) | simp [tyIn] at ht
  | .cref _ g p, t, fuel, ht, h => by
    cases t with
    | constRef q => simpa [normM, H.Val.fitsIn, legalMem, legalTy] using h
    | _ => simp [H.Val.fitsIn] at h
  | .agg fs, t, fuel, ht, h => by
    rw [H.Val.fitsIn_agg_of_ne_enum (tyIn_ne_enum ht)] at h
    cases hf : Ty.fieldTys T t with
    | none => simp [hf] at h
    | some tys =>
      rw [hf] at h
      cases fuel with
      | zero => cases t <;> simp [tyIn, Ty.fieldTys] at ht hf
      | succ fuel =>
        have hf' : Ty.fieldTys T' (legalMem t) = some (tys.map legalMem) := by
          rw [(fieldTys_widen ht).2, hf]; rfl
        have hts : ∀ t' ∈ tys, tyIn T' T fuel t' = true := by
          cases t with
          | struct n =>
            obtain ⟨-, hfs⟩ := tyIn_struct ht
            simp only [Ty.fieldTys] at hf
            exact hfs tys hf
          | array e n =>
            simp only [Ty.fieldTys] at hf
            obtain rfl := Option.some.inj hf
            intro t' ht'
            rw [(List.mem_replicate.mp ht').2]
            exact tyIn_array ht
          | _ => simp [Ty.fieldTys] at hf
        simp only [normM]
        rw [H.Val.fitsIn_agg_of_ne_enum (legalMem_ne_enum (tyIn_ne_enum ht)), hf']
        exact fitsEach_normMs fs tys fuel hts h

theorem fitsEach_normMs :
    ∀ (fs : List H.Val) (ts : List Ty) (fuel : Nat), (∀ t ∈ ts, tyIn T' T fuel t = true) →
      H.Val.fitsEach T fs ts = true → H.Val.fitsEach T' (normMs fs) (ts.map legalMem) = true
  | [], [], _, _, _ => rfl
  | v :: vs, t :: ts, fuel, hts, h => by
    simp only [H.Val.fitsEach, Bool.and_eq_true] at h
    simp only [normMs, List.map_cons, H.Val.fitsEach, Bool.and_eq_true]
    exact ⟨fitsIn_normM v t fuel (hts t (List.mem_cons_self ..)) h.1,
      fitsEach_normMs vs ts fuel (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) h.2⟩
  | [], _ :: _, _, _, h => by simp [H.Val.fitsEach] at h
  | _ :: _, [], _, _, h => by simp [H.Val.fitsEach] at h
end

theorem le_wbits (n : Nat) : n ≤ wbits n := by
  unfold wbits
  split
  · next h => simp only [narrow, Bool.or_eq_true, beq_iff_eq] at h; omega
  · exact le_refl n

/-- A value that fits `τ` is, widened, a value that fits `legalTy τ`. -/
theorem fitsIn_norm {v : H.Val} {τ : Ty} {fuel : Nat} (ht : tyIn T' T fuel τ = true)
    (h : v.fitsIn T τ = true) : (norm v).fitsIn T' (legalTy τ) = true := by
  cases v with
  | int bits x =>
    cases τ with
    | int n =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hx⟩ := h
      simp only [norm, legalTy, H.Val.fitsIn, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (le_wbits _))
    | ptr p =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hx⟩ := h
      simpa [norm, legalTy, H.Val.fitsIn, wbits, narrow] using hx
    | _ => first | (simp [H.Val.fitsIn] at h; done) | simp [tyIn] at ht
  | ptr b o =>
    cases τ with
    | int n =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, ho⟩ := h
      simpa [norm, legalTy, H.Val.fitsIn, wbits, narrow] using ho
    | ptr p => simpa [norm, legalTy, H.Val.fitsIn] using h
    | _ => first | (simp [H.Val.fitsIn] at h; done) | simp [tyIn] at ht
  | cref _ g p =>
    cases τ with
    | constRef q => simpa [norm, H.Val.fitsIn, legalTy] using h
    | _ => simp [H.Val.fitsIn] at h
  | agg fs =>
    have := fitsIn_normM (T' := T') (T := T) (.agg fs) τ fuel ht h
    cases τ with
    | int n => simp [H.Val.fitsIn, Ty.fieldTys] at h
    | ptr p => simp [H.Val.fitsIn, Ty.fieldTys] at h
    | _ => simpa [norm, normM, legalMem, legalTy] using this

/-! ## A stable type: the pass leaves its values alone -/

theorem stableTy_struct {fuel : Nat} {name : String} {tys : List Ty}
    (h : stableTy T (fuel + 1) (.struct name) = true) (hl : T.lookup name = some tys) :
    ∀ t ∈ tys, stableTy T fuel t = true := by
  simp only [stableTy, hl, List.all_eq_true] at h
  exact h

theorem stableTy_array {fuel : Nat} {e : Ty} {n : Nat}
    (h : stableTy T (fuel + 1) (.array e n) = true) : stableTy T fuel e = true := by
  simpa [stableTy] using h

mutual
theorem normM_stable :
    ∀ (v : H.Val) (t : Ty) (fuel : Nat), stableTy T fuel t = true → v.fitsIn T t = true → normM v = v
  | .int bits x, t, fuel, hs, h => by
    cases t with
    | int n =>
      simp only [stableTy, beq_iff_eq] at hs
      subst hs
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, -⟩ := h
      simp [normM, wmem_256]
    | ptr p =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, -⟩ := h
      simp [normM, wmem_256]
    | _ => first | (simp [H.Val.fitsIn] at h; done) | (cases fuel <;> simp [stableTy] at hs)
  | .ptr _ _, _, _, _, _ => rfl
  | .cref _ _ _, _, _, _, _ => rfl
  | .agg fs, t, fuel, hs, h => by
    by_cases hen : ∃ n, t = .enum n
    · obtain ⟨n, rfl⟩ := hen
      cases fuel <;> simp [stableTy] at hs
    have hne : ∀ n, t ≠ .enum n := fun n h => hen ⟨n, h⟩
    rw [H.Val.fitsIn_agg_of_ne_enum hne] at h
    cases fuel with
    | zero => cases t <;> simp [stableTy] at hs <;> simp [H.Val.fitsIn, Ty.fieldTys] at h
    | succ fuel =>
      cases t with
      | struct name =>
        simp only [Ty.fieldTys] at h
        cases hl : T.lookup name with
        | none => simp [hl] at h
        | some tys =>
          rw [hl] at h
          simp only [normM]
          rw [normMs_stable fs tys fuel (stableTy_struct hs hl) h]
      | array e n =>
        simp only [Ty.fieldTys] at h
        simp only [stableTy] at hs
        simp only [normM]
        rw [normMs_stable fs (List.replicate n e) fuel (fun t ht => by
          rw [(List.mem_replicate.mp ht).2]; exact hs) h]
      | _ => simp [Ty.fieldTys] at h

theorem normMs_stable :
    ∀ (fs : List H.Val) (tys : List Ty) (fuel : Nat), (∀ t ∈ tys, stableTy T fuel t = true) →
      H.Val.fitsEach T fs tys = true → normMs fs = fs
  | [], [], _, _, _ => rfl
  | v :: vs, t :: ts, fuel, hs, h => by
    simp only [H.Val.fitsEach, Bool.and_eq_true] at h
    simp only [normMs]
    rw [normM_stable v t fuel (hs t (List.mem_cons_self ..)) h.1,
      normMs_stable vs ts fuel (fun t' ht' => hs t' (List.mem_cons_of_mem _ ht')) h.2]
  | [], _ :: _, _, _, h => by simp [H.Val.fitsEach] at h
  | _ :: _, [], _, _, h => by simp [H.Val.fitsEach] at h
end

theorem norm_stable {v : H.Val} {t : Ty} {fuel : Nat}
    (hs : stableTy T fuel t = true) (h : v.fitsIn T t = true) : norm v = v := by
  cases v with
  | int bits x =>
    cases t with
    | int n =>
      simp only [stableTy, beq_iff_eq] at hs
      subst hs
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, -⟩ := h
      simp [norm, wbits, narrow]
    | ptr p =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, -⟩ := h
      simp [norm, wbits, narrow]
    | _ => first | (simp [H.Val.fitsIn] at h; done) | (cases fuel <;> simp [stableTy] at hs)
  | ptr _ _ => rfl
  | cref _ _ _ => rfl
  | agg fs =>
    have := normM_stable (.agg fs) t fuel hs h
    simp only [normM] at this
    simp only [norm]
    exact this

mutual
theorem fitsIn_stable :
    ∀ (v : H.Val) (t : Ty) (fuel : Nat), stableTy T fuel t = true → tyIn T' T fuel t = true →
      v.fitsIn T' (legalMem t) = v.fitsIn T t
  | .int bits x, t, fuel, hs, _ => by
    cases t with
    | int n =>
      simp only [stableTy, beq_iff_eq] at hs
      subst hs
      simp [legalMem_int, H.Val.fitsIn, wmem_256]
    | ptr p => simp [legalMem, legalTy, H.Val.fitsIn]
    | _ => simp [legalMem, legalTy, legalTy_array, H.Val.fitsIn]
  | .ptr b o, t, fuel, hs, _ => by
    cases t with
    | int n =>
      simp only [stableTy, beq_iff_eq] at hs
      subst hs
      simp [legalMem_int, H.Val.fitsIn, wmem_256]
    | ptr p => simp [legalMem, legalTy, H.Val.fitsIn]
    | _ => simp [legalMem, legalTy, legalTy_array, H.Val.fitsIn]
  | .cref _ g p, t, fuel, hs, _ => by
    cases t <;> simp [legalMem, legalTy, legalTy_array, H.Val.fitsIn]
  | .agg fs, t, fuel, hs, ht => by
    cases fuel with
    | zero =>
      cases t with
      | int n => simp [legalMem_int, H.Val.fitsIn, Ty.fieldTys]
      | ptr p => simp [legalMem, legalTy, H.Val.fitsIn, Ty.fieldTys]
      | _ => simp [stableTy] at hs
    | succ fuel =>
      cases t with
      | struct name =>
        obtain ⟨hT, hf⟩ := tyIn_struct ht
        simp only [legalMem, legalTy, H.Val.fitsIn, Ty.fieldTys, hT]
        cases hl : T.lookup name with
        | none => rfl
        | some tys =>
          simp only [Option.map_some]
          exact fitsEach_stable fs tys fuel (stableTy_struct hs hl) (hf tys hl)
      | array e n =>
        simp only [stableTy] at hs
        simp only [legalMem_array, H.Val.fitsIn, Ty.fieldTys, List.map_replicate]
        have := fitsEach_stable fs (List.replicate n e) fuel (fun t ht => by
          rw [(List.mem_replicate.mp ht).2]; exact hs)
          (fun t ht' => by rw [(List.mem_replicate.mp ht').2]; exact tyIn_array ht)
        simpa [List.map_replicate] using this
      | enum _ => simp [tyIn] at ht
      | _ => simp [legalMem, legalTy, legalTy_array, H.Val.fitsIn, Ty.fieldTys]

theorem fitsEach_stable :
    ∀ (fs : List H.Val) (tys : List Ty) (fuel : Nat), (∀ t ∈ tys, stableTy T fuel t = true) →
      (∀ t ∈ tys, tyIn T' T fuel t = true) →
      H.Val.fitsEach T' fs (tys.map legalMem) = H.Val.fitsEach T fs tys
  | [], [], _, _, _ => rfl
  | v :: vs, t :: ts, fuel, hs, hi => by
    simp only [List.map_cons, H.Val.fitsEach,
      fitsIn_stable v t fuel (hs t (List.mem_cons_self ..)) (hi t (List.mem_cons_self ..)),
      fitsEach_stable vs ts fuel (fun t' ht' => hs t' (List.mem_cons_of_mem _ ht'))
        (fun t' ht' => hi t' (List.mem_cons_of_mem _ ht'))]
  | [], _ :: _, _, _, _ => by simp [H.Val.fitsEach]
  | _ :: _, [], _, _, _ => by simp [H.Val.fitsEach]
end

end Fe.Sonatina.Stage3.Place.EvmLeg
