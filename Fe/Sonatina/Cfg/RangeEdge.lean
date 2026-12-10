import Fe.Sonatina.Cfg.RangeStep
import Fe.Sonatina.Stage3.Steps.MemLegBlock

/-!
# The facts along an edge (tier 3 of `known_bits_simplify`, `s3/kb3`)

From the claim `F` at the end of a block (`F` after its statements), the claim at the entry of a successor `dest`
(`edgeFacts`: a branch on a comparison the block made refines the intervals of its operands along each edge) and, entering
the successor from `p`, the claim after its phis (`enterFacts`: a phi's result has the interval of its operand on that
edge).  `edgeFacts_holds` and `enterFacts_holds` are the soundness.
-/

namespace Fe.Sonatina.Cfg.RangeH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- The facts after the comparison `k` took the value `pol`: an ordered comparison bounds both operands; `eq` meets them where they are
    equal, and where they differ an operand whose interval ends at the other's point loses that end (`Iv.dropPoint`). -/
def Facts.refine (F : Facts) (k : Cond) (pol : Bool) : Facts :=
  match k with
  | .cmp _ op a b =>
    match F.opIv a, F.opIv b with
    | some ia, some ib =>
      let r : Option (Iv × Iv) := match op, pol with
        | .lt, true | .ge, false => some (ia.refLt ib)
        | .ge, true | .lt, false => some (ia.refGe ib)
        | .le, true | .gt, false => some (ia.refLe ib)
        | .gt, true | .le, false => some (ia.refGt ib)
        | .eq, true | .ne, false => some (ia.meet ib, ib.meet ia)
        | .eq, false | .ne, true => some (ia.dropPoint ib, ib.dropPoint ia)
        | _, _ => none
      match r with
      | some (ia', ib') => (F.setIv a ia').setIv b ib'
      | none => F
    | _, _ => F
  | .isZero _ a =>
    match F.opIv a with
    | some ia => F.setIv a (if pol then ia.meet ⟨0, 0⟩ else ia.meet ⟨1, ia.hi⟩)
    | none => F

theorem ite_bool_inj {a b : Bool} (h : (if a then 1 else 0 : Nat) = (if b then 1 else 0)) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp at h)

/-- A value with a fact, read as an operand, is an integer of 256 bits in the interval. -/
theorem sat_of_eval {F : Facts} {e : HEnv} {o : Operand} {i : Iv} {x : Nat} (hF : F.Holds e) (hi : F.opIv o = some i)
    (hx : evalOp e o = some (.int 256 x)) : x < 2 ^ 256 ∧ i.Sat x := by
  obtain ⟨n, hn, hlt, hs⟩ := Facts.holds_opIv hF hi
  rw [hx] at hn
  obtain ⟨-, rfl⟩ := H.Val.int.inj (Option.some.inj hn)
  exact ⟨hlt, hs⟩

/-- Two refined intervals, for operands that have facts. -/
theorem holds_setIv_pair {F : Facts} {e : HEnv} {a b : Operand} {ia ib ia' ib' : Iv} {x y : Nat} (hF : F.Holds e)
    (hia : F.opIv a = some ia) (hib : F.opIv b = some ib) (hx : evalOp e a = some (.int 256 x))
    (hy : evalOp e b = some (.int 256 y)) (hs : ia'.Sat x ∧ ib'.Sat y) :
    ((F.setIv a ia').setIv b ib').Holds e := by
  obtain ⟨hx1, -⟩ := sat_of_eval hF hia hx
  obtain ⟨hy1, -⟩ := sat_of_eval hF hib hy
  refine Facts.holds_setIv (Facts.holds_setIv hF fun v hv => ⟨x, ?_, hx1, hs.1⟩) fun v hv => ⟨y, ?_, hy1, hs.2⟩
  · rw [hv] at hx
    simpa [evalOp] using hx
  · rw [hv] at hy
    simpa [evalOp] using hy

/-- A comparison that holds has a value of one bit at its destination. -/
theorem Cond.holds_dst {e : HEnv} {k : Cond} (hk : k.Holds e) :
    ∃ b : Bool, e[k.dst]? = some (.int 1 (if b then 1 else 0)) := by
  cases k with
  | cmp c op a b =>
    obtain ⟨x, y, -, -, hc⟩ := hk
    exact ⟨op.eval 256 x y, hc⟩
  | isZero c a =>
    obtain ⟨x, -, hc⟩ := hk
    exact ⟨x == 0, hc⟩

/-- The comparison `k` has the value `pol` in `e`: the facts after it hold. -/
theorem Facts.refine_holds {F : Facts} {e : HEnv} {k : Cond} {pol : Bool} (hF : F.Holds e) (hk : k.Holds e)
    (hpol : e[k.dst]? = some (.int 1 (if pol then 1 else 0))) : (F.refine k pol).Holds e := by
  cases k with
  | cmp c op a b =>
    obtain ⟨x, y, hx, hy, hc⟩ := hk
    have hev : op.eval 256 x y = pol :=
      ite_bool_inj (H.Val.int.inj (Option.some.inj (hc.symm.trans hpol))).2
    cases hia : F.opIv a with
    | none => simpa only [Facts.refine, hia] using hF
    | some ia =>
      cases hib : F.opIv b with
      | none => simpa only [Facts.refine, hia, hib] using hF
      | some ib =>
        obtain ⟨-, hsx⟩ := sat_of_eval hF hia hx
        obtain ⟨-, hsy⟩ := sat_of_eval hF hib hy
        cases op <;> cases pol <;> simp only [Facts.refine, hia, hib] <;> try exact hF
        all_goals first
          | exact holds_setIv_pair hF hia hib hx hy (Iv.refLt_sound hsx hsy (by simp [CmpOp.eval] at hev; omega))
          | exact holds_setIv_pair hF hia hib hx hy (Iv.refGe_sound hsx hsy (by simp [CmpOp.eval] at hev; omega))
          | exact holds_setIv_pair hF hia hib hx hy (Iv.refLe_sound hsx hsy (by simp [CmpOp.eval] at hev; omega))
          | exact holds_setIv_pair hF hia hib hx hy (Iv.refGt_sound hsx hsy (by simp [CmpOp.eval] at hev; omega))
          | exact holds_setIv_pair hF hia hib hx hy (Iv.refEq_sound hsx hsy (by simp [CmpOp.eval] at hev; omega))
          | exact holds_setIv_pair hF hia hib hx hy (Iv.refNe_sound hsx hsy (by simp [CmpOp.eval] at hev; omega))
  | isZero c a =>
    obtain ⟨x, hx, hc⟩ := hk
    have hev : (x == 0) = pol := ite_bool_inj (H.Val.int.inj (Option.some.inj (hc.symm.trans hpol))).2
    cases hia : F.opIv a with
    | none => simpa only [Facts.refine, hia] using hF
    | some ia =>
      obtain ⟨hx1, hsx⟩ := sat_of_eval hF hia hx
      simp only [Facts.refine, hia]
      refine Facts.holds_setIv hF fun v hv => ⟨x, ?_, hx1, ?_⟩
      · rw [hv] at hx
        simpa [evalOp] using hx
      · cases pol
        · have hx0 : x ≠ 0 := by simpa using hev
          simp only [Iv.Sat] at hsx ⊢
          simp only [Bool.false_eq_true, ↓reduceIte, Iv.meet]
          omega
        · have hx0 : x = 0 := by simpa using hev
          simp only [Iv.Sat] at hsx ⊢
          simp only [↓reduceIte, Iv.meet]
          omega

/-- The claim at the entry of `dest` from the claim `F` at the end of a block that ends in `t`: a branch on a comparison of
    the block refines its operands. -/
def edgeFacts (F : Facts) (t : HTerm) (dest : Nat) : Facts :=
  match t with
  | .base (.br (.var cv) nz z) =>
    if nz = z then F else
    match F.cond.find? (·.dst == cv) with
    | some k => if dest = nz then F.refine k true else if dest = z then F.refine k false else F
    | none => F
  | _ => F

theorem edgeFacts_holds {I : ExecutionEnv} {F : Facts} {e : HEnv} {st : H.State} {t : HTerm} {dest : Nat}
    (hF : F.Holds e) (h : H.stepTerm I e st t = .goto dest) : (edgeFacts F t dest).Holds e := by
  by_cases ht : ∃ cv nz z, t = .base (.br (.var cv) nz z)
  · obtain ⟨cv, nz, z, rfl⟩ := ht
    by_cases hnz : nz = z
    · simpa only [edgeFacts, hnz, ↓reduceIte] using hF
    · simp only [edgeFacts, hnz, ↓reduceIte]
      cases hfind : F.cond.find? (·.dst == cv) with
      | none => simpa only [hfind] using hF
      | some k =>
        simp only [hfind]
        have hk : k ∈ F.cond := List.mem_of_find?_eq_some hfind
        have hkd : k.dst = cv := by simpa using List.find?_some hfind
        have hkh := hF.2 k hk
        obtain ⟨b, hb⟩ := Cond.holds_dst hkh
        have hb' := hb
        rw [hkd] at hb'
        cases b
        · simp [H.stepTerm, evalOp, hb', Val.isScalar, State.word, Val.word] at h
          subst h
          rw [if_neg (fun h => hnz h.symm), if_pos rfl]
          exact Facts.refine_holds hF hkh hb
        · simp [H.stepTerm, evalOp, hb', Val.isScalar, State.word, Val.word] at h
          subst h
          rw [if_pos rfl]
          exact Facts.refine_holds hF hkh hb
  · have : edgeFacts F t dest = F := by
      cases t with
      | base b =>
        cases b with
        | br c nz z =>
          cases c with
          | var cv => exact absurd ⟨cv, nz, z, rfl⟩ ht
          | imm n m => rfl
        | _ => rfl
      | _ => rfl
    rw [this]
    exact hF

/-- The intervals at the entry of a block entered from `p`, after its phis, from the claim `G` at the end of `p` (refined along
    the edge): a phi's result has the interval of its operand for `p`; the other facts are those of `G` about values the
    block does not define. -/
def enterFacts (G : Facts) (blk : HBlock) (p : Nat) : List (Nat × Iv) :=
  (blk.phis.filterMap fun φ => match φ.incoming.find? (·.2 == p) with
    | some (o, _) => (G.opIv o).map (φ.dst, ·)
    | none => none) ++ (G.erase (blk.phis.map (·.dst))).iv

/-- A lookup in `A ++ B` finds in `A`, or in `B`. -/
theorem lookup_append_some {A B : List (Nat × Iv)} {v : Nat} {i : Iv} (h : (A ++ B).lookup v = some i) :
    A.lookup v = some i ∨ B.lookup v = some i := by
  induction A with
  | nil => exact Or.inr (by simpa using h)
  | cons a A ih =>
    obtain ⟨k, j⟩ := a
    by_cases hk : v == k
    · left
      simp only [List.cons_append, List.lookup, hk] at h ⊢
      exact h
    · simp only [List.cons_append, List.lookup, hk] at h ⊢
      exact ih h

/-- A lookup finds an entry of the list. -/
theorem lookup_mem {L : List (Nat × Iv)} {v : Nat} {i : Iv} (h : L.lookup v = some i) : (v, i) ∈ L := by
  induction L with
  | nil => simp [List.lookup] at h
  | cons a L ih =>
    obtain ⟨k, j⟩ := a
    by_cases hk : v == k
    · simp only [List.lookup, hk] at h
      simp only [beq_iff_eq] at hk
      subst hk
      cases h
      exact List.mem_cons_self ..
    · simp only [List.lookup, hk] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Keys the inserts do not name keep their values. -/
theorem foldl_insert_ne (k : Nat) : ∀ (ds : List (Nat × Ty)) (vs : List H.Val) (e : HEnv),
    k ∉ ds.map (·.1) →
      ((ds.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e)[k]? = e[k]?
  | [], vs, e, _ => by simp
  | d :: ds, [], e, _ => by simp
  | d :: ds, v :: vs, e, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [foldl_insert_ne k ds vs _ h.2, insert_get]
    simp [Ne.symm h.1]

/-- With distinct keys, each insert is the last for its key. -/
theorem foldl_insert_at : ∀ (ds : List (Nat × Ty)) (vs : List H.Val) (e : HEnv),
    (ds.map (·.1)).Nodup → ∀ {j : Nat} {d : Nat × Ty} {v : H.Val}, ds[j]? = some d → vs[j]? = some v →
      ((ds.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e)[d.1]? = some v
  | [], vs, e, _, j, d, v, hd, _ => by simp at hd
  | d₀ :: ds, [], e, _, j, d, v, _, hv => by simp at hv
  | d₀ :: ds, v₀ :: vs, e, hnd, 0, d, v, hd, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hd hv
    subst hd hv
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [foldl_insert_ne _ ds vs _ hnd.1, insert_get]
    simp
  | d₀ :: ds, v₀ :: vs, e, hnd, j + 1, d, v, hd, hv => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.getElem?_cons_succ] at hd hv
    simp only [List.zip_cons_cons, List.foldl_cons]
    exact foldl_insert_at ds vs _ hnd.2 hd hv

/-- The `j`th result of a `mapM` is the function at the `j`th element. -/
theorem mapM_getElem?_eq {α β : Type} (f : α → Option β) : ∀ (ps : List α) (vals : List β),
    ps.mapM f = some vals → ∀ {j : Nat} {a : α}, ps[j]? = some a → vals[j]? = f a
  | [], vals, _, j, a, h => by simp at h
  | a₀ :: ps, vals, hm, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [List.mapM_cons] at hm
    cases hf : f a₀ with
    | none => simp [hf] at hm
    | some w =>
      cases hr : ps.mapM f with
      | none => simp [hf, hr] at hm
      | some ws =>
        simp [hf, hr] at hm
        subst hm
        simp [hf]
  | a₀ :: ps, vals, hm, j + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [List.mapM_cons] at hm
    cases hf : f a₀ with
    | none => simp [hf] at hm
    | some w =>
      cases hr : ps.mapM f with
      | none => simp [hf, hr] at hm
      | some ws =>
        simp [hf, hr] at hm
        subst hm
        simpa using mapM_getElem?_eq f ps ws hr h

/-- Binding with distinct ids binds the `j`th id to the `j`th value. -/
theorem bindVals_at {structs : List (String × List Ty)} {e e₁ : HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (hnd : (ds.map (·.1)).Nodup) (h : H.bindVals structs e ds vs = some e₁) {j : Nat} {d : Nat × Ty} {v : H.Val}
    (hd : ds[j]? = some d) (hv : vs[j]? = some v) : e₁[d.1]? = some v := by
  unfold H.bindVals at h
  split at h
  · cases h
    exact foldl_insert_at ds vs e hnd hd hv
  · cases h

/-- What entering from `p` computes: the values of the phis' operands for `p`, bound to the phis' results. -/
theorem enter_vals {structs : List (String × List Ty)} {e e₁ : HEnv} {blk : HBlock} {p : Nat}
    (h : H.enter structs e (some p) blk = some e₁) :
    ∃ vals, blk.phis.mapM (fun φ => (φ.incoming.find? (·.2 == p)).bind fun (o, _) => evalOp e o) = some vals ∧
      H.bindVals structs e (blk.phis.map fun phi => (phi.dst, phi.ty)) vals = some e₁ := by
  unfold H.enter at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vals, hm, hbind⟩ := h
  exact ⟨vals, hm, hbind⟩

/-- Entering a block whose phis define distinct values: the intervals `enterFacts` gives hold after the phis. -/
theorem enterFacts_holds {structs : List (String × List Ty)} {G : Facts} {e e₁ : HEnv} {blk : HBlock} {p : Nat}
    (hG : G.Holds e) (hnd : (blk.phis.map (·.dst)).Nodup) (h : H.enter structs e (some p) blk = some e₁) :
    Facts.Holds e₁ ⟨enterFacts G blk p, []⟩ := by
  obtain ⟨vals, hm, hbind⟩ := enter_vals h
  have hframe := Fe.Sonatina.Stage3.Place.MemLeg.enter_get h
  refine ⟨fun v i hl => ?_, fun k hk => by simp at hk⟩
  unfold enterFacts at hl
  rcases lookup_append_some hl with hA | hB
  · obtain ⟨φ, hφ, hf⟩ := List.mem_filterMap.mp (lookup_mem hA)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hφ
    cases hfind : φ.incoming.find? (·.2 == p) with
    | none => simp [hfind] at hf
    | some oo =>
      obtain ⟨o, n⟩ := oo
      cases hiv : G.opIv o with
      | none => simp [hfind, hiv] at hf
      | some i' =>
        simp [hfind, hiv] at hf
        obtain ⟨rfl, rfl⟩ := hf
        obtain ⟨n', hn', hlt, hsat⟩ := Facts.holds_opIv hG hiv
        have hvj := mapM_getElem?_eq _ blk.phis vals hm hj
        simp only [hfind, Option.bind_some] at hvj
        rw [hn'] at hvj
        exact ⟨n', bindVals_at (by simpa [List.map_map, Function.comp_def] using hnd) hbind
          (j := j) (d := (φ.dst, φ.ty)) (by simp [hj]) hvj, hlt, hsat⟩
  · exact (Facts.holds_erase hG hframe).1 v i hB

/-! ## Map-backed edge refinement and block-entry checks -/

/-- The branch condition variable that `edgeFacts` inspects for terminator `t`, or `none` if none. -/
def brVar : HTerm → Option Nat
  | .base (.br (.var cv) nz z) => if nz = z then none else some cv
  | _ => none

/-- Map-backed `Facts.refine` (`FactsM.refine_equiv`). -/
def FactsM.refine (M : FactsM) (k : Cond) (pol : Bool) : FactsM :=
  match k with
  | .cmp _ op a b =>
    match M.opIv a, M.opIv b with
    | some ia, some ib =>
      let r : Option (Iv × Iv) := match op, pol with
        | .lt, true | .ge, false => some (ia.refLt ib)
        | .ge, true | .lt, false => some (ia.refGe ib)
        | .le, true | .gt, false => some (ia.refLe ib)
        | .gt, true | .le, false => some (ia.refGt ib)
        | .eq, true | .ne, false => some (ia.meet ib, ib.meet ia)
        | .eq, false | .ne, true => some (ia.dropPoint ib, ib.dropPoint ia)
        | _, _ => none
      match r with
      | some (ia', ib') => (M.setIv a ia').setIv b ib'
      | none => M
    | _, _ => M
  | .isZero _ a =>
    match M.opIv a with
    | some ia => M.setIv a (if pol then ia.meet ⟨0, 0⟩ else ia.meet ⟨1, ia.hi⟩)
    | none => M

theorem FactsM.refine_equiv {target : Option Nat} {M : FactsM} {F : Facts} (h : M.Equiv target F) (k : Cond) (pol : Bool) :
    (M.refine k pol).Equiv target (F.refine k pol) := by
  cases k with
  | cmp _ op a b =>
    unfold FactsM.refine Facts.refine
    simp only [h.opIv_eq]
    cases F.opIv a with
    | none => exact h
    | some ia =>
      cases F.opIv b with
      | none => exact h
      | some ib =>
        dsimp only
        split
        · exact (h.setIv_equiv _ _).setIv_equiv _ _
        · exact h
  | isZero _ a =>
    unfold FactsM.refine Facts.refine
    simp only [h.opIv_eq]
    cases F.opIv a with
    | none => exact h
    | some ia => exact h.setIv_equiv _ _

theorem FactsM.Equiv.refine_equiv {target : Option Nat} {M : FactsM} {F : Facts} (h : M.Equiv target F) (k : Cond) (pol : Bool) :
    (M.refine k pol).Equiv target (F.refine k pol) := FactsM.refine_equiv h k pol

/-- Map-backed `edgeFacts` (`edgeFactsM_equiv`). -/
def edgeFactsM (M : FactsM) (t : HTerm) (dest : Nat) : FactsM :=
  match t with
  | .base (.br (.var _) nz z) =>
    if nz = z then M else
    match M.cond.head? with
    | some k => if dest = nz then M.refine k true else if dest = z then M.refine k false else M
    | none => M
  | _ => M

theorem edgeFactsM_equiv {M : FactsM} {F : Facts} {t : HTerm} (h : M.Equiv (brVar t) F) (dest : Nat) :
    (edgeFactsM M t dest).Equiv (brVar t) (edgeFacts F t dest) := by
  cases t with
  | base bi =>
    cases bi with
    | br c nz z =>
      cases c with
      | imm _ _ => exact h
      | var cv =>
        unfold edgeFactsM edgeFacts
        by_cases hnz : nz = z
        · subst hnz; simp only [↓reduceIte]; exact h
        · have hbv : brVar (.base (.br (.var cv) nz z)) = some cv := by simp [brVar, hnz]
          rw [hbv] at h ⊢
          simp only [hnz, ↓reduceIte, h.head?_cond_eq]
          cases F.cond.find? (·.dst == cv) with
          | none => exact h
          | some k =>
            by_cases h1 : dest = nz
            · subst h1; simp only [↓reduceIte]; exact h.refine_equiv k true
            · by_cases h2 : dest = z
              · subst h2; simp only [Ne.symm hnz, ↓reduceIte]; exact h.refine_equiv k false
              · simp only [h1, h2, ↓reduceIte]; exact h
    | _ => exact h
  | _ => exact h

private theorem lookup_append_eq {α : Type} : ∀ (A B : List (Nat × α)) (v : Nat),
    (A ++ B).lookup v = match A.lookup v with | some x => some x | none => B.lookup v
  | [], B, v => rfl
  | (k, x) :: A, B, v => by
    by_cases hv : (v == k) = true
    · simp [List.lookup, hv]
    · have hvf : (v == k) = false := Bool.eq_false_iff.mpr hv
      simp [List.lookup, hvf, lookup_append_eq A B v]

private theorem foldl_phiDsts_isSome : ∀ (ps : List Phi) (m : Steps.NatMap Unit) (v : Nat),
    ((ps.foldl (fun m φ => m.insert φ.dst ()) m).find? v).isSome =
      ((m.find? v).isSome || (ps.map (·.dst)).contains v)
  | [], m, v => by simp
  | φ :: ps, m, v => by
    simp only [List.foldl_cons, List.map_cons, List.contains_cons, foldl_phiDsts_isSome ps,
      Steps.NatMap.find?_insert]
    by_cases hv : v = φ.dst
    · subst hv; simp
    · simp [hv, beq_false_of_ne hv]

/-- Check `Facts.impliesIv (enterFacts F blk p) c` directly on `G : FactsM`, avoiding materializing `F.iv` as a list
    (`impliesEnterM_eq`). -/
def impliesEnterM (G : FactsM) (blk : HBlock) (p : Nat) (c : List (Nat × Iv)) : Bool :=
  if blk.phis.isEmpty then
    c.all fun q => match G.getIv q.1 with
      | some j => j.subset q.2
      | none => false
  else
    let phiIvs := blk.phis.filterMap fun φ => match φ.incoming.find? (·.2 == p) with
      | some (o, _) => (G.opIv o).map (φ.dst, ·)
      | none => none
    let phiMap : Steps.NatMap Iv := .ofList phiIvs
    let phiDsts : Steps.NatMap Unit := blk.phis.foldl (fun m φ => m.insert φ.dst ()) .empty
    c.all fun q =>
      let iv? := match phiMap.find? q.1 with
        | some j => some j
        | none => if (phiDsts.find? q.1).isSome then none else G.getIv q.1
      match iv? with
      | some j => j.subset q.2
      | none => false

theorem impliesEnterM_eq {target : Option Nat} {G : FactsM} {F : Facts} (h : G.Equiv target F)
    (blk : HBlock) (p : Nat) (c : List (Nat × Iv)) :
    impliesEnterM G blk p c = Facts.impliesIv (enterFacts F blk p) c := by
  have hphi : (blk.phis.filterMap fun φ => match φ.incoming.find? (·.2 == p) with
      | some (o, _) => (G.opIv o).map (φ.dst, ·)
      | none => none) =
      (blk.phis.filterMap fun φ => match φ.incoming.find? (·.2 == p) with
      | some (o, _) => (F.opIv o).map (φ.dst, ·)
      | none => none) := by
    congr 1; funext φ; cases φ.incoming.find? (·.2 == p) with
    | none => rfl
    | some oo => dsimp only; rw [h.opIv_eq]
  have herase : ∀ (ds : List Nat) (M : FactsM) (v : Nat),
      (M.erase ds).getIv v = if ds.contains v then none else M.getIv v := by
    intro ds
    induction ds with
    | nil => intro M v; simp [FactsM.erase, FactsM.getIv]
    | cons d ds ih =>
      intro M v
      have hstep : (M.erase (d :: ds)).getIv v = ((⟨M.iv.insert d none, M.cond⟩ : FactsM).erase ds).getIv v := rfl
      rw [hstep, ih ⟨M.iv.insert d none, M.cond⟩ v, List.contains_cons]
      by_cases hd : (v == d) = true
      · have hvd : v = d := beq_iff_eq.mp hd
        subst hvd
        simp [FactsM.getIv, Steps.NatMap.find?_insert]
      · have hdf : (v == d) = false := Bool.eq_false_iff.mpr hd
        have hne : v ≠ d := fun heq => hd (by simp [heq])
        simp [FactsM.getIv, Steps.NatMap.find?_insert, hne, hdf]
  have hlookup : ∀ v, (enterFacts F blk p).lookup v =
      match (blk.phis.filterMap fun φ => match φ.incoming.find? (·.2 == p) with
          | some (o, _) => (G.opIv o).map (φ.dst, ·)
          | none => none).lookup v with
      | some j => some j
      | none => if (blk.phis.map (·.dst)).contains v then none else G.getIv v := by
    intro v
    unfold enterFacts
    rw [lookup_append_eq, hphi]
    have he := (h.erase_equiv (blk.phis.map (·.dst))).1 v
    rw [← he, herase]
    cases List.lookup v (List.filterMap (fun φ => match List.find? (fun x => x.2 == p) φ.incoming with
      | some (o, _) => Option.map (fun x => (φ.dst, x)) (F.opIv o)
      | none => none) blk.phis) <;> rfl
  unfold impliesEnterM Facts.impliesIv
  split
  · rename_i hemp
    have hnil : blk.phis = [] := List.isEmpty_iff.mp hemp
    congr 1; funext q
    rw [hlookup q.1, hnil]; rfl
  · dsimp only
    congr 1; funext q
    rw [hlookup q.1, Steps.NatMap.find?_ofList, foldl_phiDsts_isSome]
    simp only [Steps.NatMap.find?_empty, Option.isSome_none, Bool.false_or]
    cases List.lookup q.1 (List.filterMap (fun φ => match List.find? (fun x => x.2 == p) φ.incoming with
      | some (o, _) => Option.map (fun x => (φ.dst, x)) (G.opIv o)
      | none => none) blk.phis) <;> rfl

/-- Compute the live intervals at the entry of `blk` entered from `p` directly from `G : FactsM`,
    visiting only `blk.phis` and the variables in `live`. -/
def enterLiveM (G : FactsM) (blk : HBlock) (p : Nat) (live : List Nat) : List (Nat × Iv) :=
  if blk.phis.isEmpty then
    live.filterMap fun v => (G.getIv v).map (v, ·)
  else
    let phiIvs := blk.phis.filterMap fun φ => match φ.incoming.find? (·.2 == p) with
      | some (o, _) => (G.opIv o).map (φ.dst, ·)
      | none => none
    let phiDsts : Steps.NatMap Unit := blk.phis.foldl (fun m φ => m.insert φ.dst ()) .empty
    phiIvs ++ live.filterMap fun v =>
      if (phiDsts.find? v).isSome then none else (G.getIv v).map (v, ·)

end Fe.Sonatina.Cfg.RangeH
