import Fe.Sonatina.Cfg.PtrValid

/-!
# `stepInst` keeps pointers valid

`IRes.Valid n r`: an instruction that goes on gives values valid among `n` blocks and a state with `n`
blocks and valid memory.  `stepInst_valid`: from an environment valid among `n = st.blocks.size` blocks
and valid memory, every result of `stepInst` is (`n` is `st.blocks.size`; the allocations are not
`stepInst`'s but `HStep`'s, `PtrValidRun.lean`).
-/

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina

/-- The result of an instruction that goes on is values valid among `n` blocks and a valid state of
    `n` blocks; any other result says nothing. -/
def IRes.Valid (n : Nat) : IRes → Prop
  | .ok vals st' => (∀ v ∈ vals, v.Valid n) ∧ st'.blocks.size = n ∧ MemValid st'
  | _ => True

theorem IRes.Valid.same {st : State} {vals : List Val} (hv : ∀ v ∈ vals, v.Valid st.blocks.size)
    (hm : MemValid st) : IRes.Valid st.blocks.size (.ok vals st) := ⟨hv, rfl, hm⟩

theorem IRes.Valid.one {st : State} {v : Val} (hv : v.Valid st.blocks.size) (hm : MemValid st) :
    IRes.Valid st.blocks.size (.ok [v] st) :=
  .same (fun w hw => by simp at hw; subst hw; exact hv) hm

theorem IRes.Valid.int {st : State} (bits x : Nat) (hm : MemValid st) :
    IRes.Valid st.blocks.size (.ok [.int bits x] st) := .one trivial hm

theorem IRes.Valid.write {st : State} (hm : MemValid st) (r : Range) {cs : List MByte}
    (hcs : ∀ c ∈ cs, c.Valid st.blocks.size) : IRes.Valid st.blocks.size (.ok [] (st.write r cs)) := by
  refine ⟨by simp, ?_, hm.write r hcs⟩
  cases r with
  | empty => rfl
  | «at» b o => exact write_blocks_size st b o cs

theorem IRes.Valid.writeBytes {st : State} (hm : MemValid st) (r : Range) (bs : ByteArray) :
    IRes.Valid st.blocks.size (.ok [] (st.writeBytes r bs)) :=
  .write hm r fun c hc => by
    simp only [List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial

theorem IRes.Valid.stuck (n : Nat) (why : String) : IRes.Valid n (.stuck why) := trivial
theorem IRes.Valid.ub (n : Nat) : IRes.Valid n .ub := trivial
theorem IRes.Valid.exit (n : Nat) (e : Exit World) : IRes.Valid n (.exit e) := trivial
theorem IRes.Valid.diverge (n : Nat) : IRes.Valid n .diverge := trivial

/-- The world changes, the blocks do not. -/
theorem liftFe_valid {α : Type} {I : ExecutionEnv} {st : State} (hm : MemValid st) (m : FeM α)
    (k : α → State → IRes) (hk : ∀ a w, IRes.Valid st.blocks.size (k a { st with world := w })) :
    IRes.Valid st.blocks.size (liftFe I st m k) := by
  unfold liftFe
  split
  · trivial
  · trivial
  · exact hk _ _

/-! ## Operations on values -/

theorem ptrBin_valid {n : Nat} {op : BinOp} {b o k : Nat} {pf : Bool} {r : Val} (hb : b < n)
    (h : ptrBin op b o k pf = some r) : r.Valid n := by
  unfold ptrBin at h
  split at h <;> first
    | (simp only [Option.some.injEq] at h; subst h; exact hb)
    | (split at h <;> first | (simp only [Option.some.injEq] at h; subst h; exact hb) | cases h)
    | cases h

theorem binVal_valid {n : Nat} {st : State} {op : BinOp} {x y r : Val} (hx : x.Valid n)
    (hy : y.Valid n) (h : binVal st op x y = some r) : r.Valid n := by
  unfold binVal at h
  by_cases hc : (op.generic || x.bits != y.bits) = true
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h
    cases x with
    | int bx a =>
      cases y with
      | int by' b => simp only [Option.some.injEq] at h; subst h; trivial
      | ptr b o =>
        simp only [Option.some.injEq] at h
        subst h
        cases hp : ptrBin op b o a false with
        | none => simp [hp, Val.Valid]
        | some r' => simp only [hp, Option.getD_some]; exact ptrBin_valid hy hp
      | agg _ => cases h
      | cref _ _ _ => cases h
    | ptr b o =>
      cases y with
      | int by' k =>
        simp only [Option.some.injEq] at h
        subst h
        cases hp : ptrBin op b o k true with
        | none => simp [hp, Val.Valid]
        | some r' => simp only [hp, Option.getD_some]; exact ptrBin_valid hx hp
      | ptr b' o' => simp only [Option.some.injEq] at h; subst h; trivial
      | agg _ => cases h
      | cref _ _ _ => cases h
    | agg _ => cases h
    | cref _ _ _ => cases h

theorem castVal_valid {n : Nat} {st : State} {op : CastOp} {x r : Val} {ty : Ty} (hx : x.Valid n)
    (h : castVal st op x ty = some r) : r.Valid n := by
  unfold castVal at h
  by_cases hv : (!Ty.value ty) = true
  · rw [if_pos hv] at h; cases h
  · rw [if_neg hv] at h
    split at h
    all_goals first
      | (simp only [Option.some.injEq] at h; subst h; first | trivial | assumption)
      | cases h

/-! ## Aggregates, zeros, loads and stores of typed values -/

theorem mapM_some_forall {α β : Type} {f : α → Option β} {P : β → Prop} :
    ∀ {l : List α} {vs : List β}, l.mapM f = some vs → (∀ a ∈ l, ∀ v, f a = some v → P v) →
      ∀ v ∈ vs, P v
  | [], vs, h, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | a :: l, vs, h, hp => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v0, h0, ws, hws, rfl⟩ := h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hp a (List.mem_cons_self ..) _ h0
    · exact mapM_some_forall hws (fun a' ha' => hp a' (List.mem_cons_of_mem _ ha')) v hv

theorem Val.ValidAll.replicate {n : Nat} {z : Val} (hz : z.Valid n) (k : Nat) :
    Val.ValidAll n (List.replicate k z) := by
  rw [Val.ValidAll.iff]
  intro v hv
  rw [List.eq_of_mem_replicate hv]
  exact hz

theorem Val.zeroOf_valid {n : Nat} (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty) (v : Val), Val.zeroOf structs fuel ty = some v → v.Valid n := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty v h
    cases ty <;> simp [Val.zeroOf] at h <;> first | (subst h; trivial) | (obtain ⟨-, rfl⟩ := h; trivial)
  | succ fuel ih =>
    intro ty v h
    cases ty with
    | struct name =>
      simp only [Val.zeroOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨tys, -, vs, hvs, rfl⟩ := h
      simp only [Val.Valid]
      rw [Val.ValidAll.iff]
      exact mapM_some_forall hvs fun t _ w hw => ih t w hw
    | array elem len =>
      simp only [Val.zeroOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨z, hz, rfl⟩ := h
      simp only [Val.Valid]
      exact Val.ValidAll.replicate (ih elem z hz) len
    | _ => simp [Val.zeroOf] at h <;> first | (subst h; trivial) | (obtain ⟨-, rfl⟩ := h; trivial)

theorem Val.enumParts_valid {n : Nat} {v : Val} (hv : v.Valid n) {bits t : Nat} {fs : List Val}
    (h : v.enumParts = some (bits, t, fs)) : Val.ValidAll n fs := by
  unfold Val.enumParts at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    simp only [Val.Valid, Val.ValidAll] at hv
    exact hv.2.1
  · cases h

theorem ginitToVal_valid {n : Nat} (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty) (g : GInit) (v : Val), ginitToVal structs fuel ty g = some v → v.Valid n := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty g v h
    cases ty <;> cases g <;> simp [ginitToVal] at h <;> first
      | (obtain ⟨-, rfl⟩ := h; trivial)
      | (subst h; trivial)
  | succ fuel ih =>
    intro ty g v h
    cases ty <;> cases g <;> simp [ginitToVal] at h <;> first
      | (obtain ⟨-, rfl⟩ := h; trivial)
      | (subst h; trivial)
      | skip
    all_goals first
      | (obtain ⟨-, a, ha, rfl⟩ := h
         simp only [Val.Valid]
         rw [Val.ValidAll.iff]
         exact mapM_some_forall ha fun t _ w hw => ih _ _ w hw)
      | (rename_i name fields
         cases hl : List.lookup name structs with
         | none => simp [hl] at h
         | some ftys =>
           simp only [hl, Option.bind_some] at h
           split at h
           · rcases Option.map_eq_some_iff.mp h with ⟨vs, hvs, rfl⟩
             simp only [Val.Valid]
             rw [Val.ValidAll.iff]
             exact mapM_some_forall hvs fun p _ w hw => ih p.1 p.2 w hw
           · cases h)

/-- An invariant of the accumulator of a monadic fold in `Option`. -/
theorem foldlM_inv {α β : Type} {g : β → α → Option β} {P : β → Prop} :
    ∀ (L : List α) (s : β), (∀ s a t, a ∈ L → P s → g s a = some t → P t) → P s → ∀ t,
      L.foldlM g s = some t → P t
  | [], s, _, hs, t, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact hs
  | a :: L, s, hg, hs, t, h => by
    rw [List.foldlM_cons, Option.bind_eq_bind] at h
    obtain ⟨s', hs', hrest⟩ := Option.bind_eq_some_iff.mp h
    exact foldlM_inv L s' (fun s'' a' t' ha' => hg s'' a' t' (List.mem_cons_of_mem _ ha'))
      (hg s a s' (List.mem_cons_self ..) hs hs') t hrest

theorem cellsFold_valid {n : Nat} {f : Ty → Val → Option (List MByte)} {tys : List Ty} {fs : List Val}
    (hf : ∀ t v c, v ∈ fs → f t v = some c → ∀ x ∈ c, x.Valid n) {cs : List MByte}
    (h : cellsFold f tys fs = some cs) : ∀ x ∈ cs, x.Valid n := by
  unfold cellsFold at h
  split at h
  · refine foldlM_inv (P := fun acc : List MByte => ∀ x ∈ acc, x.Valid n) _ [] ?_ (by simp) cs h
    intro acc p t hp hacc hg
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hg
    obtain ⟨c, hc, rfl⟩ := hg
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hacc x hx
    · exact hf p.1 p.2 c (List.of_mem_zip hp).2 hc x hx
  · cases h

theorem Val.cellsOf_valid {n : Nat} (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty) (v : Val) (cs : List MByte), v.Valid n →
      Val.cellsOf structs fuel ty v = some cs → ∀ x ∈ cs, x.Valid n := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty v cs hv h
    cases ty <;> simp [Val.cellsOf] at h <;> first
      | (subst h; exact Val.cells_valid v hv)
      | skip
  | succ fuel ih =>
    intro ty v cs hv h
    cases ty with
    | enum name =>
      simp only [Val.cellsOf] at h
      cases hep : v.enumParts with
      | none => rw [hep] at h; cases h
      | some p =>
        obtain ⟨bits, t, fs⟩ := p
        rw [hep] at h
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨tb, vs⟩, he, h2⟩ := h
        split at h2
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h2
          obtain ⟨tys, -, c', hc', total, -, rfl⟩ := h2
          intro x hx
          simp only [List.mem_append] at hx
          have hfs := Val.ValidAll.iff.mp (Val.enumParts_valid hv hep)
          rcases hx with (hx | hx) | hx
          · exact Val.cells_valid (Val.int bits t) trivial x hx
          · exact cellsFold_valid (fun t' v' c hv' hc => ih t' v' c (hfs v' hv') hc) hc' x hx
          · simp only [enumPad] at hx
            rw [List.eq_of_mem_replicate hx]
            trivial
        · cases h2
    | _ =>
      first
        | (simp [Val.cellsOf] at h; subst h; exact Val.cells_valid v hv)
        | (cases v with
           | agg fs =>
             simp only [Val.cellsOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
             obtain ⟨tys, -, hc⟩ := h
             have hfs := Val.ValidAll.iff.mp hv
             exact cellsFold_valid (fun t' v' c hv' hc' => ih t' v' c (hfs v' hv') hc') hc
           | _ => simp [Val.cellsOf] at h)

/-- The fields a fold of loads collects are valid if each load is. -/
theorem foldlM_load_valid {n : Nat} {tys : List Ty} {g : Nat → Ty → Option (Val × Nat)} {o : Nat}
    (hg : ∀ o' t v m, g o' t = some (v, m) → v.Valid n) {a : List Val × Nat}
    (h : tys.foldlM (fun (acc : List Val × Nat) t =>
      (g (o + acc.2) t).bind fun x => some (acc.1 ++ [x.1], acc.2 + x.2)) ([], 0) = some a) :
    Val.ValidAll n a.1 := by
  rw [Val.ValidAll.iff]
  refine foldlM_inv (P := fun acc : List Val × Nat => ∀ x ∈ acc.1, x.Valid n) _ ([], 0) ?_
    (by simp) a h
  intro acc t' t _ hacc hgt
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hgt
  obtain ⟨p, hp, rfl⟩ := hgt
  intro x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hacc x hx
  · exact hg _ t' p.1 p.2 (by simpa using hp)

theorem State.loadTy_valid {st : State} (hm : MemValid st) (structs : List (String × List Ty)) (b : Nat) :
    ∀ (fuel o : Nat) (ty : Ty) (v : Val) (k : Nat), st.loadTy structs b fuel o ty = some (v, k) →
      v.Valid st.blocks.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro o ty v k h
    cases ty <;> simp [State.loadTy] at h <;> exact State.load_valid hm h.1
  | succ fuel ih =>
    intro o ty v k h
    cases ty with
    | int bits | ptr p | objRef p =>
      all_goals (simp [State.loadTy] at h; exact State.load_valid hm h.1)
    | _ =>
      all_goals
        simp only [State.loadTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨tys, -, a, hf, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact foldlM_load_valid (fun o' t v m hv => ih o' t v m hv) hf

theorem State.loadV_valid {st : State} (hm : MemValid st) (structs : List (String × List Ty)) (b : Nat) :
    ∀ (fuel o : Nat) (ty : Ty) (v : Val) (k : Nat), st.loadV structs b fuel o ty = some (v, k) →
      v.Valid st.blocks.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro o ty v k h
    cases ty <;> simp [State.loadV] at h <;> exact State.load_valid hm h.2.1
  | succ fuel ih =>
    intro o ty v k h
    cases ty with
    | int bits | ptr p | objRef p =>
      all_goals (simp [State.loadV] at h; exact State.load_valid hm h.2.1)
    | enum name =>
      simp only [State.loadV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨⟨tb, vs⟩, he, a1, ha1, h2⟩ := h
      have hta : a1.1.Valid st.blocks.size := by
        split at ha1
        · simp only [Option.map_eq_some_iff] at ha1
          obtain ⟨t', ht', rfl⟩ := ha1
          exact State.load_valid hm ht'
        · cases ha1
      split at h2
      · split at h2
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h2
          obtain ⟨tys, -, ⟨fs, m⟩, hf, n', -, he'⟩ := h2
          simp only [Prod.mk.injEq] at he'
          obtain ⟨rfl, -⟩ := he'
          have := foldlM_load_valid (fun o' t v m hv => ih o' t v m hv) hf
          exact ⟨hta, this, trivial⟩
        · cases h2
      · cases h2
    | _ =>
      all_goals
        simp only [State.loadV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨tys, -, a, hf, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact foldlM_load_valid (fun o' t v m hv => ih o' t v m hv) hf

theorem ofSonatina_valid {n : Nat} {r : Sonatina.Val} {v : Val} (h : ofSonatina r = some v) : v.Valid n := by
  cases r <;> simp_all [ofSonatina, Val.Valid]
  subst h; trivial

theorem State.write_size (st : State) (r : Range) (cs : List MByte) :
    (st.write r cs).blocks.size = st.blocks.size := by
  cases r with
  | empty => rfl
  | «at» b o => exact write_blocks_size st b o cs

theorem callH_valid {I : ExecutionEnv} {st : State} (hm : MemValid st) (ar : Range) (al : Nat) (rr : Range)
    (rl : UInt256) (fe : ByteArray → FeM (UInt256 × ByteArray)) :
    IRes.Valid st.blocks.size (callH I st ar al rr rl fe) := by
  unfold callH
  split
  · trivial
  · refine liftFe_valid hm _ _ fun a w => ?_
    obtain ⟨z, o⟩ := a
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      simp only [List.mem_singleton] at hv
      subst hv
      trivial
    · exact State.write_size _ rr _
    · exact (hm.world w).writeBytes rr _

theorem evmH_valid {I : ExecutionEnv} {st : State} (hm : MemValid st) {op : EvmOp} {args : List Val}
    (hargs : ∀ v ∈ args, v.Valid st.blocks.size) : IRes.Valid st.blocks.size (evmH I st op args) := by
  unfold evmH
  simp only []
  split
  · trivial
  split
  · refine liftFe_valid hm _ _ fun a w => ?_
    show IRes.Valid _ (match a.mapM ofSonatina with | some vs => IRes.ok vs { st with world := w } | none => IRes.stuck _)
    split
    · next vs hvs =>
      exact ⟨fun v hv => mapM_some_forall hvs (fun r _ v h => ofSonatina_valid h) v hv, rfl, hm.world w⟩
    · trivial
  · split
    all_goals (repeat' split)
    all_goals first
      | exact IRes.Valid.ub _
      | exact IRes.Valid.exit _ _
      | exact IRes.Valid.diverge _
      | exact IRes.Valid.stuck _ _
      | exact callH_valid hm _ _ _ _ _
      | exact IRes.Valid.int _ _ hm
      | exact IRes.Valid.writeBytes hm _ _
      | exact IRes.Valid.write hm _ (Val.cells_valid _ (hargs _ (by simp)))
      | exact IRes.Valid.write hm _ (fun c hc => by
          simp only [List.mem_map] at hc
          obtain ⟨c', hc', rfl⟩ := hc
          exact (hm.cells _ _ c' hc').init)
      | exact IRes.Valid.one (State.load_valid hm (by assumption)) hm
      | (refine liftFe_valid hm _ _ fun a w => ?_
         exact ⟨by simp [Val.Valid], rfl, hm.world w⟩)
      | skip

set_option hygiene false in
/-- Closes a leaf of `stepInst_valid`'s case analysis: the instruction stops, gives an integer, an
    operand's value, a pointer into an operand's block, or a pure operation's, a load's or a
    zero's result, or writes valid cells. -/
macro "valid_close" : tactic => `(tactic| first
  | exact IRes.Valid.ub _
  | exact IRes.Valid.exit _ _
  | exact IRes.Valid.diverge _
  | exact IRes.Valid.stuck _ _
  | exact IRes.Valid.int _ _ hm
  | (refine IRes.Valid.one (binVal_valid ?_ ?_ ‹binVal _ _ _ _ = some _›) hm <;> exact hop _ _ ‹_›)
  | (refine IRes.Valid.one (castVal_valid ?_ ‹castVal _ _ _ _ = some _›) hm; exact hop _ _ ‹_›)
  | exact IRes.Valid.one (State.load_valid hm ‹_›) hm
  | exact IRes.Valid.one (State.loadTy_valid hm _ _ _ _ _ _ _ ‹_›) hm
  | exact IRes.Valid.one (State.loadV_valid hm _ _ _ _ _ _ _ ‹_›) hm
  | exact IRes.Valid.one (Val.zeroOf_valid _ _ _ _ ‹_›) hm
  | exact IRes.Valid.one (ginitToVal_valid _ _ _ _ _ ‹_›) hm
  | (have h := hop _ _ ‹evalOp _ _ = some (Val.ptr _ _)›
     refine IRes.Valid.one ?_ hm
     simpa [Val.Valid] using h)
  | (refine IRes.Valid.same ?_ hm; simp; done)
  | exact IRes.Valid.one (hop _ _ ‹_›) hm
  | exact hop _ _ ‹_›
  | exact IRes.Valid.write hm _ (Val.cells_valid _ (hop _ _ ‹_›))
  | exact IRes.Valid.writeBytes hm _ _
  | (refine ⟨fun v hv => ?_, rfl, hm⟩
     simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
     rcases hv with rfl | rfl
     · first
         | (refine binVal_valid ?_ ?_ ‹binVal _ _ _ _ = some _› <;> exact hop _ _ ‹_›)
         | trivial
     · trivial))


section arms1

variable {c : Ctx} {I : ExecutionEnv} {env : HEnv} {st : State}

theorem stepInst_valid_bin (he : EnvValid st.blocks.size env) (hm : MemValid st) (op : BinOp)
    (a b : Operand) : IRes.Valid st.blocks.size (stepInst c I env st (.base (.bin op a b))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_select (he : EnvValid st.blocks.size env) (hm : MemValid st) (x a b : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.select x a b))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first
    | valid_close
    | (apply IRes.Valid.one _ hm; valid_close)

end arms1

section arms2

variable {c : Ctx} {I : ExecutionEnv} {env : HEnv} {st : State}

theorem stepInst_valid_cmp (he : EnvValid st.blocks.size env) (hm : MemValid st) (cop : CmpOp) (a b : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.cmp cop a b))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_isZero (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.isZero a))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_not (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.not a))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_neg (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.neg a))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_clz (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.clz a))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_ctz (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.ctz a))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_ovf (he : EnvValid st.blocks.size env) (hm : MemValid st) (oop : OvfOp) (a b : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.ovf oop a b))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  cases oop <;> simp only [] <;> (repeat' split) <;> valid_close

theorem stepInst_valid_sat (he : EnvValid st.blocks.size env) (hm : MemValid st) (sop : SatOp) (a b : Operand) (ty : Ty) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.sat sop a b ty))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_cast (he : EnvValid st.blocks.size env) (hm : MemValid st) (cop : CastOp) (a : Operand) (ty : Ty) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.cast cop a ty))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_mload (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) (ty : Ty) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.mload a ty))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_mstore (he : EnvValid st.blocks.size env) (hm : MemValid st) (a v : Operand) (ty : Ty) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.mstore a v ty))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_memzero (he : EnvValid st.blocks.size env) (hm : MemValid st) (d l : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.memzero d l))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_blackBox (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.blackBox a))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_symAddr (he : EnvValid st.blocks.size env) (hm : MemValid st) (s : String) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.symAddr s))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

theorem stepInst_valid_symSize (he : EnvValid st.blocks.size env) (hm : MemValid st) (s : String) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.symSize s))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals valid_close

end arms2

theorem evalAggArg_valid {c : Ctx} {n : Nat} {env : HEnv} (he : EnvValid n env) {a : AggArg} {v : Val}
    (h : evalAggArg c env a = some v) : v.Valid n := by
  cases a with
  | op o => exact evalOp_valid he h
  | zero ty =>
    simp only [evalAggArg] at h
    split at h
    · cases h
    · exact Val.zeroOf_valid _ _ _ _ h

set_option hygiene false in
/-- More leaves of `stepInst_valid`: aggregates, enums, and results that are fields of a valid
    aggregate. -/
macro "valid_close2" : tactic => `(tactic| first
  | (refine IRes.Valid.one ?_ hm; simp [Val.Valid]; done)
  | exact IRes.Valid.one (by
      simp only [Val.Valid]
      rw [Val.ValidAll.iff]
      exact mapM_some_forall ‹_› fun a _ v h => evalAggArg_valid he h) hm
  | exact IRes.Valid.one (by
      have := hop _ _ ‹evalOp _ _ = some (Val.agg _)›
      simp only [Val.Valid] at this
      exact Val.ValidAll.iff.mp this _ (List.mem_of_getElem? ‹_›)) hm
  | exact IRes.Valid.one (by
      have := Val.enumParts_valid (hop _ _ ‹_›) ‹Val.enumParts _ = _›
      exact Val.ValidAll.iff.mp this _ (List.mem_of_getElem? ‹_›)) hm
  | exact IRes.Valid.one (by
      simp only [Val.Valid, Val.ValidAll]
      refine ⟨trivial, ?_, trivial⟩
      rw [Val.ValidAll.iff]
      exact mapM_some_forall ‹_› fun a _ v h => evalAggArg_valid he h) hm
  | exact evmH_valid hm (mapM_evalOp_valid he ‹_›)
  | exact IRes.Valid.write hm _ (Val.cellsOf_valid _ _ _ _ _ (hop _ _ ‹_›) ‹_›)
  | exact IRes.Valid.write hm _ (Val.cells_valid _ (hop _ _ ‹_›)))

section arms3

variable {c : Ctx} {I : ExecutionEnv} {env : HEnv} {st : State}

theorem stepInst_valid_evm (he : EnvValid st.blocks.size env) (hm : MemValid st) (eop : EvmOp) (args : List Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.evm eop args))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_malloc (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.malloc a))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_alloca (he : EnvValid st.blocks.size env) (hm : MemValid st) (ty : Ty) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.alloca ty))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_funcPtr (he : EnvValid st.blocks.size env) (hm : MemValid st) (s : String) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.funcPtr s))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_insertValue (he : EnvValid st.blocks.size env) (hm : MemValid st) (a i v : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.insertValue a i v))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_extractValue (he : EnvValid st.blocks.size env) (hm : MemValid st) (a i : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.extractValue a i))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_keccakWords (he : EnvValid st.blocks.size env) (hm : MemValid st) (ws : List Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.keccakWords ws))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_call (he : EnvValid st.blocks.size env) (hm : MemValid st) (g : String) (args : List Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.base (.call g args))) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_gep (he : EnvValid st.blocks.size env) (hm : MemValid st) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.gep baseTy base idxs)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_mloadBytes (he : EnvValid st.blocks.size env) (hm : MemValid st) (a l : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.mloadBytes a l)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_truncNuw (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) (ty : Ty) :
    IRes.Valid st.blocks.size (stepInst c I env st (.truncNuw a ty)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_aggMake (he : EnvValid st.blocks.size env) (hm : MemValid st) (ty : Ty) (args : List AggArg) :
    IRes.Valid st.blocks.size (stepInst c I env st (.aggMake ty args)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_extractConst (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) (k : Nat) :
    IRes.Valid st.blocks.size (stepInst c I env st (.extractConst a k)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_enumMake (he : EnvValid st.blocks.size env) (hm : MemValid st) (name : String) (variant : Nat) (args : List AggArg) :
    IRes.Valid st.blocks.size (stepInst c I env st (.enumMake name variant args)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_enumTag (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.enumTag a)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_enumIsVariant (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) (variant : Nat) :
    IRes.Valid st.blocks.size (stepInst c I env st (.enumIsVariant a variant)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_enumAssertVariant (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) (variant : Nat) :
    IRes.Valid st.blocks.size (stepInst c I env st (.enumAssertVariant a variant)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_enumExtract (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) (variant idx : Nat) :
    IRes.Valid st.blocks.size (stepInst c I env st (.enumExtract a variant idx)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_enumGetTag (he : EnvValid st.blocks.size env) (hm : MemValid st) (name : String) (obj : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.enumGetTag name obj)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_enumAssertVariantRef (he : EnvValid st.blocks.size env) (hm : MemValid st) (name : String) (obj : Operand) (variant : Nat) :
    IRes.Valid st.blocks.size (stepInst c I env st (.enumAssertVariantRef name obj variant)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_enumProj (he : EnvValid st.blocks.size env) (hm : MemValid st) (name : String) (obj : Operand) (variant idx : Nat) :
    IRes.Valid st.blocks.size (stepInst c I env st (.enumProj name obj variant idx)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_divOvf (he : EnvValid st.blocks.size env) (hm : MemValid st) (dop : DivOvfOp) (a b : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.divOvf dop a b)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_bswap (he : EnvValid st.blocks.size env) (hm : MemValid st) (a : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.bswap a)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_objAlloc (he : EnvValid st.blocks.size env) (hm : MemValid st) (ty : Ty) :
    IRes.Valid st.blocks.size (stepInst c I env st (.objAlloc ty)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_objProj (he : EnvValid st.blocks.size env) (hm : MemValid st) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.objProj baseTy base idxs)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_objIndex (he : EnvValid st.blocks.size env) (hm : MemValid st) (baseTy : Ty) (base idx : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.objIndex baseTy base idx)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_objLoad (he : EnvValid st.blocks.size env) (hm : MemValid st) (ty : Ty) (obj : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.objLoad ty obj)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_objMaterializeStack (he : EnvValid st.blocks.size env) (hm : MemValid st) (ty : Ty) (obj : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.objMaterializeStack ty obj)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_objStore (he : EnvValid st.blocks.size env) (hm : MemValid st) (ty : Ty) (obj val : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.objStore ty obj val)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_objStoreV (he : EnvValid st.blocks.size env) (hm : MemValid st) (ty : Ty) (obj val : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.objStoreV ty obj val)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_constRef (he : EnvValid st.blocks.size env) (hm : MemValid st) (ty : Ty) (g : String) :
    IRes.Valid st.blocks.size (stepInst c I env st (.constRef ty g)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_constProj (he : EnvValid st.blocks.size env) (hm : MemValid st) (baseTy : Ty) (base : Operand) (idxs : List Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.constProj baseTy base idxs)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_constIndex (he : EnvValid st.blocks.size env) (hm : MemValid st) (baseTy : Ty) (base idx : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.constIndex baseTy base idx)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

theorem stepInst_valid_constLoad (he : EnvValid st.blocks.size env) (hm : MemValid st) (ty : Ty) (ref : Operand) :
    IRes.Valid st.blocks.size (stepInst c I env st (.constLoad ty ref)) := by
  have hop : ∀ o v, evalOp env o = some v → v.Valid st.blocks.size := fun o v h => evalOp_valid he h
  unfold stepInst
  simp only []
  repeat' split
  all_goals first | valid_close | valid_close2

end arms3

/-- `stepInst` keeps pointers valid: from an environment valid among the state's blocks and valid
    memory, an instruction that goes on gives valid values and a valid state of as many blocks. -/
theorem stepInst_valid {c : Ctx} {I : ExecutionEnv} {env : HEnv} {st : State}
    (he : EnvValid st.blocks.size env) (hm : MemValid st) (i : HInst) :
    IRes.Valid st.blocks.size (stepInst c I env st i) := by
  cases i with
  | base i =>
    cases i with
    | bin op a b => exact stepInst_valid_bin he hm op a b
    | cmp cop a b => exact stepInst_valid_cmp he hm cop a b
    | isZero a => exact stepInst_valid_isZero he hm a
    | not a => exact stepInst_valid_not he hm a
    | neg a => exact stepInst_valid_neg he hm a
    | clz a => exact stepInst_valid_clz he hm a
    | ctz a => exact stepInst_valid_ctz he hm a
    | ovf oop a b => exact stepInst_valid_ovf he hm oop a b
    | sat sop a b ty => exact stepInst_valid_sat he hm sop a b ty
    | cast cop a ty => exact stepInst_valid_cast he hm cop a ty
    | select x a b => exact stepInst_valid_select he hm x a b
    | evm eop args => exact stepInst_valid_evm he hm eop args
    | mload a ty => exact stepInst_valid_mload he hm a ty
    | mstore a v ty => exact stepInst_valid_mstore he hm a v ty
    | memzero d l => exact stepInst_valid_memzero he hm d l
    | malloc a => exact stepInst_valid_malloc he hm a
    | alloca ty => exact stepInst_valid_alloca he hm ty
    | symAddr s => exact stepInst_valid_symAddr he hm s
    | symSize s => exact stepInst_valid_symSize he hm s
    | funcPtr s => exact stepInst_valid_funcPtr he hm s
    | blackBox a => exact stepInst_valid_blackBox he hm a
    | insertValue a i v => exact stepInst_valid_insertValue he hm a i v
    | extractValue a i => exact stepInst_valid_extractValue he hm a i
    | keccakWords ws => exact stepInst_valid_keccakWords he hm ws
    | call g args => exact stepInst_valid_call he hm g args
  | gep baseTy base idxs => exact stepInst_valid_gep he hm baseTy base idxs
  | mloadBytes a l => exact stepInst_valid_mloadBytes he hm a l
  | truncNuw a ty => exact stepInst_valid_truncNuw he hm a ty
  | aggMake ty args => exact stepInst_valid_aggMake he hm ty args
  | extractConst a k => exact stepInst_valid_extractConst he hm a k
  | enumMake name variant args => exact stepInst_valid_enumMake he hm name variant args
  | enumTag a => exact stepInst_valid_enumTag he hm a
  | enumIsVariant a variant => exact stepInst_valid_enumIsVariant he hm a variant
  | enumAssertVariant a variant => exact stepInst_valid_enumAssertVariant he hm a variant
  | enumExtract a variant idx => exact stepInst_valid_enumExtract he hm a variant idx
  | enumGetTag name obj => exact stepInst_valid_enumGetTag he hm name obj
  | enumAssertVariantRef name obj variant => exact stepInst_valid_enumAssertVariantRef he hm name obj variant
  | enumProj name obj variant idx => exact stepInst_valid_enumProj he hm name obj variant idx
  | divOvf dop a b => exact stepInst_valid_divOvf he hm dop a b
  | bswap a => exact stepInst_valid_bswap he hm a
  | objAlloc ty => exact stepInst_valid_objAlloc he hm ty
  | objProj baseTy base idxs => exact stepInst_valid_objProj he hm baseTy base idxs
  | objIndex baseTy base idx => exact stepInst_valid_objIndex he hm baseTy base idx
  | objLoad ty obj => exact stepInst_valid_objLoad he hm ty obj
  | objMaterializeStack ty obj => exact stepInst_valid_objMaterializeStack he hm ty obj
  | objStore ty obj val => exact stepInst_valid_objStore he hm ty obj val
  | objStoreV ty obj val => exact stepInst_valid_objStoreV he hm ty obj val
  | constRef ty g => exact stepInst_valid_constRef he hm ty g
  | constProj baseTy base idxs => exact stepInst_valid_constProj he hm baseTy base idxs
  | constIndex baseTy base idx => exact stepInst_valid_constIndex he hm baseTy base idx
  | constLoad ty ref => exact stepInst_valid_constLoad he hm ty ref

end Fe.Sonatina.H
