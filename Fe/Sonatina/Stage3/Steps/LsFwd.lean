import Fe.Sonatina.Stage3.Steps.LsFacts
import Fe.Sonatina.Stage3.Steps.AliasGenV
import Fe.Sonatina.Stage3.Steps.AggAlias
import Fe.Sonatina.Cfg.AggFactsV

/-!
# Forwarding as aliases (`s3/loops`, `load_store`, hop A; `object_load_store`, T-OLS-2)

`MemAvailHint.fwdOf` lists the loads of a function (`mload` or `obj.load`) that a fact of their block forwards (`scanBody`, from
the facts claimed at the block's entry, `Entry`), each with the fact's value or, for a load inside a fact's bytes, the value `x` the
planner proposes (`X`), the chain of `extract_value`s along the field path from the fact's value.  A checker substitutes those
values for the loads' results (`mapFunc L f`): a client of the aliases (`AliasGen.ClientV` at `SimInv.eqSubV`).  At a load
`v ↦ o` the facts of its point hold (`LsFacts.tr_inv` and, across a call, `LsFacts.tr_call` along the block, with the private
roots `P` the checker computes once (`privRoots`, `PrivOk`), from the facts claimed at its entry, which the facts at the
end of each predecessor give: `hintOk`), so the fact the scan used holds, and the load reads what the fact says (`load_of_reads`):
`o`'s value, or the field at the path of the fact's value (`reads_field`), which the chain `x` holds wherever it is in scope
(`chain_val`, from the `extract_value`s' definitions, `DefPoint extractSpec`).  So the load gives `o`'s value (`hid_fwd`).

An entry may also have the value of another entry's: a load `v` the scan forwards to `y`, itself a forwarded load `y ↦ o`, is
given `o` (`StoFwd.resolve`, `fwdWf_chain`).  The scan's value `y` is then in scope at `v` (`fwd_dom`: a fact's value is, and `y`
is no `extract_value`), so its alias holds there and `v` gives `o`'s value too.
-/
namespace Fe.Sonatina.Stage3.Place.LsFwd

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Cfg.RangeH (predsOf)
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.LsAvail
open Fe.Sonatina.Stage3.Place.LsFacts
open Fe.Sonatina.Stage3.Place.AliasGen
open Fe.Sonatina.Stage3.Place.ImmFold

/-- The facts the scan has at the point before statement `k` of the block: those claimed at its entry, run through the statements
    before `k`. -/
def factsAt (R : Entry) (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) (blk : HBlock) (k : Nat) :
    List Fact :=
  (blk.body.take k).foldl (tr structs f P) (EntryHint.get R blk.id)

theorem factsAt_zero (R : Entry) (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) (blk : HBlock) :
    factsAt R structs f P blk 0 = EntryHint.get R blk.id := rfl

theorem factsAt_succ {R : Entry} {structs : List (String × List Ty)} {f : HFunc} {P : Steps.NatMap Unit} {blk : HBlock}
    {k : Nat} {s : HStmt} (hs : blk.body[k]? = some s) :
    factsAt R structs f P blk (k + 1) = tr structs f P (factsAt R structs f P blk k) s := by
  unfold factsAt
  rw [List.take_add_one, List.foldl_append]
  simp [hs]

/-- The facts at the end of a block are those of the point after its last statement. -/
theorem exitOf_eq (R : Entry) (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) (blk : HBlock) :
    EntryHint.exitOf (tr structs f P) R blk = factsAt R structs f P blk blk.body.length := by
  simp [EntryHint.exitOf, factsAt]

theorem scanBody_mem {structs : List (String × List Ty)} {f : HFunc} {P : Steps.NatMap Unit} {X : List (Nat × Nat)}
    {rm : Nat → Bool} :
    ∀ (body : List HStmt) (F : List Fact) {v : Nat} {o : Operand}, (v, o) ∈ scanBody structs f P X rm F body →
      ∃ k s, body[k]? = some s ∧ fwdAt structs f X ((body.take k).foldl (tr structs f P) F) s = some (v, o) ∧
        rm v = true
  | [], F, v, o, h => by simp [scanBody] at h
  | s :: ss, F, v, o, h => by
    simp only [scanBody, List.mem_append] at h
    rcases h with h | h
    · cases hf : fwdAt structs f X F s with
      | none => simp [hf] at h
      | some p =>
        obtain ⟨y, val⟩ := p
        simp only [hf] at h
        split at h
        · next hrm =>
          simp only [List.mem_singleton, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨0, s, rfl, by simpa using hf, hrm⟩
        · simp at h
    · obtain ⟨k, s', hs', hf, hrm⟩ := scanBody_mem ss _ h
      exact ⟨k + 1, s', by simpa using hs', by simpa [List.take_succ_cons, List.foldl_cons] using hf, hrm⟩

/-- An entry of `fwdOf` is at a load of a block of `f`, with the facts of its point. -/
theorem fwdOf_mem {structs : List (String × List Ty)} {f : HFunc} {P : Steps.NatMap Unit} {X : List (Nat × Nat)}
    {R : Entry} (hP : hPre f = true) {rm : Nat → Bool} {v : Nat} {o : Operand} (h : (v, o) ∈ fwdOf structs f P X R rm) :
    ∃ b k blk s, f.block? b = some blk ∧ blk.body[k]? = some s ∧
      fwdAt structs f X (factsAt R structs f P blk k) s = some (v, o) ∧ rm v = true := by
  unfold fwdOf fwdOfWith at h
  obtain ⟨blk, hbm, h⟩ := List.mem_flatMap.mp h
  rw [scanBodyM_eq, Steps.NatMap.find?_ofList] at h
  obtain ⟨k, s, hs, hf, hrm⟩ := scanBody_mem blk.body (EntryHint.get R blk.id) h
  exact ⟨blk.id, k, blk, s, hblock?_of_mem hP hbm, hs, hf, hrm⟩

theorem loadOf_spec {i : HInst} {a : Operand} {ty : Ty} (h : loadOf i = some (a, ty)) :
    i = .base (.mload a ty) ∨ i = .objLoad ty a := by
  cases i with
  | base i =>
    cases i <;> simp [loadOf] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl rfl
  | objLoad ty' a' =>
    simp only [loadOf, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr rfl
  | _ => simp [loadOf] at h

/-- What the scan forwards a load to: the value of the fact at its place, or a chain `x` of `extract_value`s along the field
    path, in a fact's bytes, of the load's place. -/
theorem fwdAt_spec {structs : List (String × List Ty)} {f : HFunc} {X : List (Nat × Nat)} {F : List Fact} {s : HStmt}
    {v : Nat} {o : Operand} (h : fwdAt structs f X F s = some (v, o)) :
    ∃ a ty r off n, (s.inst = .base (.mload a ty) ∨ s.inst = .objLoad ty a) ∧ s.dsts = [(v, ty)] ∧
      access structs f a ty = some (r, off, n) ∧ Ty.hType structs H.sizeFuel ty = true ∧
      ((∃ φ, F.find? (·.at r off ty) = some φ ∧ φ.val = o) ∨
        (∃ x φ, o = .var x ∧ φ ∈ F ∧ φ.field structs f r off n ty x = true) ∨
        (∃ x, o = .var x ∧ aggMatch structs f F r off ty x = true)) := by
  cases hl : loadOf s.inst with
  | none => simp [fwdAt, hl] at h
  | some p =>
    obtain ⟨a, ty⟩ := p
    rcases hd : s.dsts with _ | ⟨⟨y, τ⟩, _ | ⟨d₂, ds⟩⟩
    · simp [fwdAt, hl, hd] at h
    · simp only [fwdAt, hl, hd] at h
      cases hacc : access structs f a ty with
      | none => simp [hacc] at h
      | some q =>
        obtain ⟨r, off, n⟩ := q
        simp only [hacc] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨rfl, hh⟩ := hc
          cases hx : (X.lookup y).bind fun x =>
              if F.any (·.field structs f r off n τ x) || aggMatch structs f F r off τ x then some (y, Operand.var x) else none with
          | some p =>
            rw [hx] at h
            obtain rfl : p = (v, o) := Option.some.inj h
            obtain ⟨x, -, hx'⟩ := Option.bind_eq_some_iff.mp hx
            split at hx'
            · rename_i hor
              simp only [Option.some.injEq, Prod.mk.injEq] at hx'
              obtain ⟨rfl, rfl⟩ := hx'
              rcases Bool.or_eq_true_iff.mp hor with hany | hagg
              · obtain ⟨φ, hφ, hfd⟩ := List.any_eq_true.mp hany
                exact ⟨a, τ, r, off, n, loadOf_spec hl, rfl, hacc, hh, .inr (.inl ⟨x, φ, rfl, hφ, hfd⟩)⟩
              · exact ⟨a, τ, r, off, n, loadOf_spec hl, rfl, hacc, hh, .inr (.inr ⟨x, rfl, hagg⟩)⟩
            · cases hx'
          | none =>
            rw [hx] at h
            obtain ⟨φ, hfind, rfl, rfl⟩ : ∃ φ, F.find? (·.at r off τ) = some φ ∧ y = v ∧ φ.val = o := by simpa using h
            exact ⟨a, τ, r, off, n, loadOf_spec hl, rfl, hacc, hh, .inl ⟨φ, hfind, rfl⟩⟩
        · cases h
    · simp [fwdAt, hl, hd] at h

/-! ## What a load at a fact's place gives -/

/-- A typed load (`mload` or `obj.load`) at a type of H, at a place where the cells read as `v` (`Reads`), that gives values,
    gives `v`. -/
theorem load_of_reads {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {i : HInst} {a : Operand} {ty : Ty}
    {vals : List H.Val} {blk off n : Nat} {v : H.Val} (hi : i = .base (.mload a ty) ∨ i = .objLoad ty a)
    (hh : Ty.hType c.structs H.sizeFuel ty = true) (hn : H.sizeOf c.structs H.sizeFuel ty = some n) (hn0 : 0 < n)
    (ha : H.evalOp e a = some (.ptr blk off)) (hr : Reads c.structs st blk off n ty v)
    (h : H.stepInst c I e st i = .ok vals st') : vals = [v] := by
  obtain ⟨x, w, n₀, hx, -, rfl, hsz, hval, hagg⟩ := stepInst_load_ok hi hh h
  rw [ha] at hx
  obtain rfl := Option.some.inj hx
  obtain rfl : n = n₀ := Option.some.inj (hn.symm.trans hsz)
  unfold Reads at hr
  by_cases hv : Ty.value ty = true
  · obtain ⟨-, blk₂, o₂, hrange, hload⟩ := hval hv
    obtain ⟨hrng, -⟩ := MemAvail.range_ptr hrange (by omega)
    obtain ⟨hb₂, ho₂⟩ : blk₂ = blk ∧ o₂ = off := by simpa using hrng
    rw [hb₂, ho₂] at hload
    rw [ite_eq_left hv] at hr
    rw [Option.some.inj (hload.symm.trans hr)]
  · have hv' : Ty.value ty = false := by simpa using hv
    obtain ⟨blk₂, o₂, m', hrange, hload⟩ := hagg hv' hn0
    obtain ⟨hrng, -⟩ := MemAvail.range_ptr hrange hn0
    obtain ⟨hb₂, ho₂⟩ : blk₂ = blk ∧ o₂ = off := by simpa using hrng
    rw [hb₂, ho₂] at hload
    rw [ite_eq_right hv] at hr
    have := State.loadTy_of_cells c.structs st blk H.sizeFuel ty v n off hh hn hr.1 hr.2
    rw [(Prod.mk.inj (Option.some.inj (hload.symm.trans this))).1]

/-! ## Fields -/

/-- The field `k` of an aggregate: what `extract_value` by `k` gives. -/
def fieldOf (k : Nat) : H.Val → Option H.Val
  | .agg fs => fs[k]?
  | _ => none

/-- The value at a path of field and element indices: what the chain of `extract_value`s along it gives. -/
def extractPath : H.Val → List Nat → Option H.Val
  | v, [] => some v
  | v, k :: p => (fieldOf k v).bind (extractPath · p)

theorem extractPath_append (k : Nat) : ∀ (p : List Nat) (v : H.Val),
    extractPath v (p ++ [k]) = (extractPath v p).bind (fieldOf k)
  | [], v => by
    simp only [List.nil_append, extractPath, Option.bind_some]
    cases fieldOf k v <;> rfl
  | j :: p, v => by simp only [List.cons_append, extractPath, Option.bind_assoc, extractPath_append k p]

/-- The fields of a type of H are types of H, at one level of nesting less. -/
theorem hType_fieldTys {structs : List (String × List Ty)} {F : Nat} {T : Ty} {ts : List Ty}
    (hh : Ty.hType structs (F + 1) T = true) (hts : T.fieldTys structs = some ts) : ∀ t ∈ ts, Ty.hType structs F t = true := by
  cases T with
  | struct name =>
    simp only [Ty.fieldTys] at hts
    simp only [Ty.hType, hts, List.all_eq_true] at hh
    exact hh
  | array e len =>
    simp only [Ty.fieldTys, Option.some.injEq] at hts
    subst hts
    intro t ht
    rw [List.eq_of_mem_replicate ht]
    simpa [Ty.hType] using hh
  | _ => simp [Ty.fieldTys] at hts

/-- A value of a type of H has as many cells as the type's size. -/
theorem cells_len {structs : List (String × List Ty)} {F : Nat} (hF : F ≤ H.sizeFuel) {t : Ty} {u : H.Val} {n : Nat}
    (hh : Ty.hType structs F t = true) (hs : H.sizeOf structs H.sizeFuel t = some n) (hu : u.fitsIn structs t = true) :
    u.cells.length = n := by
  obtain ⟨m, hm⟩ := Ty.hType_sizeOf structs F t hh
  rw [Option.some.inj (hs.symm.trans (sizeOf_mono structs F t m H.sizeFuel hF hm))]
  exact Val.fitsIn_cells_length structs F t u m hh hm hu

/-- An aggregate value of a type with fields: its fields fit them. -/
theorem agg_of_fitsIn {structs : List (String × List Ty)} {T : Ty} {ts : List Ty} {v : H.Val}
    (hv : v.fitsIn structs T = true) (hts : T.fieldTys structs = some ts) :
    ∃ fs, v = .agg fs ∧ Val.fitsEach structs fs ts = true := by
  have hne : ∀ n, T ≠ .enum n := fun n hn => by subst hn; simp [Ty.fieldTys] at hts
  cases v with
  | agg fs =>
    rw [Val.fitsIn_agg_of_ne_enum hne, hts] at hv
    exact ⟨fs, rfl, hv⟩
  | _ => cases T <;> simp_all [Val.fitsIn, Ty.fieldTys]

/-- The field `fieldAt` finds: its value fits its type, and the cells at its byte are the field's cells there. -/
theorem fieldAt_cells {structs : List (String × List Ty)} {F : Nat} (hF : F ≤ H.sizeFuel) :
    ∀ {ts : List Ty} {fs : List H.Val} {δ k d : Nat} {t : Ty}, fieldAt structs ts δ = some (k, d, t) →
      (∀ t ∈ ts, Ty.hType structs F t = true) → Val.fitsEach structs fs ts = true →
      ∃ u, fs[k]? = some u ∧ u.fitsIn structs t = true ∧ Ty.hType structs F t = true ∧ d < u.cells.length ∧
        ∀ m, d + m ≤ u.cells.length → ((Val.cellsAll fs).drop δ).take m = (u.cells.drop d).take m
  | [], _, _, _, _, _, h, _, _ => by simp [fieldAt] at h
  | t₀ :: ts, fs, δ, k, d, t, h, hh, hf => by
    cases fs with
    | nil => simp [Val.fitsEach] at hf
    | cons u fs =>
      simp only [Val.fitsEach, Bool.and_eq_true] at hf
      have hh₀ := hh t₀ (List.mem_cons_self ..)
      simp only [fieldAt] at h
      cases hs : H.sizeOf structs H.sizeFuel t₀ with
      | none => simp [hs] at h
      | some sz =>
        have hlen := cells_len hF hh₀ hs hf.1
        simp only [hs] at h
        split at h
        · rename_i hδ
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨u, rfl, hf.1, hh₀, by omega, fun m hm => ?_⟩
          simp only [Val.cellsAll]
          rw [List.drop_append_of_le_length (by omega)]
          exact List.take_append_of_le_length (by simp only [List.length_drop]; omega)
        · rename_i hδ
          obtain ⟨⟨k', d', t'⟩, h', hk⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl, rfl⟩ := hk
          obtain ⟨u', hu', hfit, hht, hdu, hc⟩ := fieldAt_cells hF h' (fun t ht => hh t (List.mem_cons_of_mem _ ht)) hf.2
          refine ⟨u', by simpa using hu', hfit, hht, hdu, fun m hm => ?_⟩
          rw [← hc m hm]
          simp only [Val.cellsAll]
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hlen]

/-- The field at a path of a value of a type of H: the field's value fits the field's type, and the cells of the value at the
    field's byte are the field's cells. -/
theorem fieldPath_cells {structs : List (String × List Ty)} {τ : Ty} {nτ : Nat} (hτ : Ty.hType structs H.sizeFuel τ = true)
    (hnτ : H.sizeOf structs H.sizeFuel τ = some nτ) :
    ∀ (fuel F : Nat) {T : Ty} {δ : Nat} {p : List Nat} {v : H.Val}, F ≤ H.sizeFuel →
      fieldPath structs fuel T δ τ = some p → Ty.hType structs F T = true → v.fitsIn structs T = true →
      ∃ w, extractPath v p = some w ∧ w.fitsIn structs τ = true ∧ (v.cells.drop δ).take nτ = w.cells
  | 0, _, _, _, _, _, _, h, _, _ => by simp [fieldPath] at h
  | fuel + 1, F, T, δ, p, v, hF, h, hh, hfit => by
    simp only [fieldPath] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain rfl : [] = p := Option.some.inj h
      refine ⟨v, rfl, hfit, ?_⟩
      rw [List.drop_zero, List.take_of_length_le (by rw [cells_len hF hh hnτ hfit])]
    · cases hts : T.fieldTys structs with
      | none => simp [hts] at h
      | some ts =>
        cases hfa : fieldAt structs ts δ with
        | none => simp [hts, hfa] at h
        | some q =>
          obtain ⟨k, d, t⟩ := q
          simp only [hts, hfa] at h
          obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := by
            cases F with
            | zero => cases T <;> simp [Ty.hType, Ty.fieldTys] at hh hts
            | succ F' => exact ⟨F', rfl⟩
          obtain ⟨fs, rfl, hfe⟩ := agg_of_fitsIn hfit hts
          obtain ⟨u, hu, hut, hht, hdu, hsl⟩ := fieldAt_cells (by omega) hfa (hType_fieldTys hh hts) hfe
          obtain ⟨w, hw, hwt, hwc⟩ := fieldPath_cells hτ hnτ fuel F' (by omega) hp' hht hut
          have hwl : w.cells.length = nτ := cells_len (le_refl _) hτ hnτ hwt
          have hdl : d + nτ ≤ u.cells.length := by
            have := congrArg List.length hwc
            simp only [List.length_take, List.length_drop, hwl, Nat.min_def] at this
            split at this <;> omega
          refine ⟨w, by simp [extractPath, fieldOf, hu, hw], hwt, ?_⟩
          rw [show (H.Val.agg fs).cells = Val.cellsAll fs by simp [Val.cells], hsl nτ hdl, hwc]

/-- Where a fact's value reads, its field at a path reads the value at that path. -/
theorem reads_field {structs : List (String × List Ty)} {st : H.State} {blk off len : Nat} {T τ : Ty} {v : H.Val}
    {δ n : Nat} {p : List Nat} (hT : Ty.hType structs H.sizeFuel T = true)
    (hlen : H.sizeOf structs H.sizeFuel T = some len) (hτ : Ty.hType structs H.sizeFuel τ = true)
    (hn : H.sizeOf structs H.sizeFuel τ = some n) (hp : fieldPath structs fieldFuel T δ τ = some p) (hin : δ + n ≤ len)
    (h : Reads structs st blk off len T v) : ∃ w, extractPath v p = some w ∧ Reads structs st blk (off + δ) n τ w := by
  unfold Reads at h
  by_cases hv : Ty.value T = true
  · have hft : T.fieldTys structs = none := by cases T <;> simp_all [Ty.value, Ty.fieldTys]
    simp only [fieldFuel, fieldPath, hft] at hp
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain rfl : [] = p := Option.some.inj hp
      obtain rfl : n = len := Option.some.inj (hn.symm.trans hlen)
      rw [ite_eq_left hv] at h
      exact ⟨v, rfl, by unfold Reads; rw [ite_eq_left hv]; simpa using h⟩
    · cases hp
  · rw [ite_eq_right hv] at h
    obtain ⟨w, hw, hwt, hwc⟩ := fieldPath_cells hτ hn fieldFuel H.sizeFuel (le_refl _) hp hT h.1
    have hcells : st.cellsAt blk (off + δ) n = w.cells := by
      rw [cellsAt_slice st blk off len δ n hin, h.2, hwc]
    refine ⟨w, hw, ?_⟩
    have hload := State.loadTy_of_cells structs st blk H.sizeFuel τ w n (off + δ) hτ hn hwt hcells
    unfold Reads
    by_cases hvτ : Ty.value τ = true
    · rw [ite_eq_left hvτ]
      rw [State.loadTy_value structs st blk H.sizeFuel (off + δ) hvτ] at hload
      obtain ⟨w', hw', hwm⟩ := Option.map_eq_some_iff.mp hload
      obtain ⟨rfl, -⟩ := Prod.mk.inj hwm
      exact hw'
    · rw [ite_eq_right hvτ]
      exact ⟨hwt, hcells⟩

/-! ## The `extract_value` chains -/

/-- `t = extract_value w k` or `t = agg.make T args`: a statement of one result. -/
def extractSupp (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [_], .extractConst (.var _) _ => true
  | [_], .aggMake _ _ => true
  | _, _ => false

theorem extractSupp_inv {s : HStmt} (h : extractSupp s = true) :
    ∃ t ty, s.dsts = [(t, ty)] ∧
      ((∃ w k, s.inst = .extractConst (.var w) k) ∨ (∃ T args, s.inst = .aggMake T args)) := by
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨t, ty⟩, _ | ⟨d₂, ds⟩⟩
  · simp [extractSupp] at h
  · cases i with
    | extractConst a k =>
      cases a with
      | var w => exact ⟨t, ty, rfl, .inl ⟨w, k, rfl⟩⟩
      | imm _ _ => simp [extractSupp] at h
    | aggMake T args => exact ⟨t, ty, rfl, .inr ⟨T, args, rfl⟩⟩
    | _ => simp [extractSupp] at h
  · simp [extractSupp] at h

private theorem mapM_evalAggArg_congr {c : H.Ctx} {e e' : HEnv} :
    ∀ {args : List AggArg}, (∀ a ∈ args, ∀ o, a = .op o → ∀ x ∈ o.ids, e[x]? = e'[x]?) →
      args.mapM (H.evalAggArg c e) = args.mapM (H.evalAggArg c e')
  | [], _ => rfl
  | a :: as, h => by
    have ha : H.evalAggArg c e a = H.evalAggArg c e' a := by
      cases a with
      | zero _ => rfl
      | op o =>
        cases o with
        | imm _ _ => rfl
        | var x =>
          simp only [H.evalAggArg, H.evalOp]
          exact h (.op (.var x)) (List.mem_cons_self ..) (.var x) rfl x (by simp [Operand.ids])
    simp only [List.mapM_cons, ha]
    rw [mapM_evalAggArg_congr fun a' ha' => h a' (List.mem_cons_of_mem _ ha')]

/-- The `extract_value`s and `agg.make`s of a function, with the value they compute. -/
def extractSpec (c : H.Ctx) : DefSpec c where
  supp := extractSupp
  val s e _ := match s.inst with
    | .extractConst (.var w) k => (e[w]?).bind (fieldOf k)
    | .aggMake _ args => (args.mapM (H.evalAggArg c e)).map H.Val.agg
    | _ => none
  Q _ := True
  single {s} h := by
    obtain ⟨t, ty, hd, -⟩ := extractSupp_inv h
    exact ⟨t, ty, hd⟩
  run {I e st st' s vals} h _ hs := by
    obtain ⟨t, ty, -, ⟨w, k, hi⟩ | ⟨T, args, hi⟩⟩ := extractSupp_inv h
    · cases hs with
      | ok hx =>
        rw [hi] at hx
        obtain ⟨fs, u, hw, hu, rfl⟩ := AggAlias.stepInst_extract_ok hx
        exact ⟨u, by simp [hi, hw, fieldOf, hu], rfl⟩
      | alloca hs' => rw [hi] at hs'; cases hs'
      | objAlloc hs' => rw [hi] at hs'; cases hs'
      | malloc hs' => rw [hi] at hs'; cases hs'
    · cases hs with
      | ok hx =>
        rw [hi] at hx
        simp only [H.stepInst] at hx
        cases hm : args.mapM (H.evalAggArg c e) with
        | none => simp [hm] at hx
        | some vs =>
          simp only [hm] at hx
          split at hx
          · simp only [H.IRes.ok.injEq] at hx
            exact ⟨.agg vs, by simp [hi, hm], hx.1.symm⟩
          · split at hx
            · simp only [H.IRes.ok.injEq] at hx
              exact ⟨.agg vs, by simp [hi, hm], hx.1.symm⟩
            · cases hx
      | alloca hs' => rw [hi] at hs'; cases hs'
      | objAlloc hs' => rw [hi] at hs'; cases hs'
      | malloc hs' => rw [hi] at hs'; cases hs'
  agree {s e e' _} h hn := by
    obtain ⟨t, ty, -, ⟨w, k, hi⟩ | ⟨T, args, hi⟩⟩ := extractSupp_inv h
    · simp only [hi]
      rw [hn (.var w) (by simp [hi, HInst.ops]) w (by simp [Operand.ids])]
    · simp only [hi]
      congr 1
      exact mapM_evalAggArg_congr fun a ha o hao x hx =>
        hn o (by rw [hi]; simp [HInst.ops, List.mem_filterMap]; exact ⟨a, ha, by simp [hao, AggArg.operand?]⟩) x hx
  stab _ _ _ := rfl

/-- Where a chain of `extract_value`s from `v` along a path is in scope, it holds the value at the path of `v`'s value. -/
theorem chain_val {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State} (hX : DefPoint (extractSpec c) f b k e st)
    (v : Operand) : ∀ (rp : List Nat) (x : Nat), chainTo f v x rp = true → (rp ≠ [] → DomAt f.skel f.dom b k x) →
      (H.evalOp e v).bind (extractPath · rp.reverse) = e[x]?
  | [], x, h, _ => by
    simp only [chainTo, beq_iff_eq] at h
    subst h
    cases hx : e[x]? <;> simp [extractPath, H.evalOp, hx]
  | j :: rp, x, h, hx => by
    simp only [chainTo] at h
    cases hdx : defStmt f x with
    | none => simp [hdx] at h
    | some s =>
      simp only [hdx] at h
      obtain ⟨w, j', hi, hj, hch⟩ : ∃ w j', s.inst = .extractConst (.var w) j' ∧ j = j' ∧ chainTo f v w rp = true := by
        split at h
        · rename_i _ _ d w j' hd hi
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact ⟨w, j', hi, h.1, h.2⟩
        · cases h
      obtain ⟨ba, ka, blkx, hbx, hsx, hxm⟩ := defStmt_pos hP hdx
      have hsupp : (extractSpec c).supp s = true := by
        obtain ⟨t, ty, hd⟩ : ∃ t ty, s.dsts = [(t, ty)] := by
          obtain ⟨d, hd⟩ : ∃ d, s.dsts = [d] := by
            split at h
            · rename_i _ _ d w j' hd hi
              exact ⟨d, hd⟩
            · cases h
          exact ⟨d.1, d.2, hd⟩
        simp [extractSpec, extractSupp, hd, hi]
      have hxd := hx (by simp)
      obtain ⟨hops, u, hu, hval⟩ := hX ba ka blkx s hbx hsx hsupp x hxm hxd
      have hwdom : DomAt f.skel f.dom ba ka w := hops (.var w) (by simp [hi, HInst.ops]) w rfl
      have ih := chain_val hP hb hr hX v rp w hch fun hne => by
        obtain ⟨j₂, rp₂, rfl⟩ := List.exists_cons_of_ne_nil hne
        cases hdw : defStmt f w with
        | none => simp [chainTo, hdw] at hch
        | some sw =>
          obtain ⟨bw, kw, blkw, hbw, hsw, hwm⟩ := defStmt_pos hP hdw
          exact domAt_trans hP hr hb (stmtAt_of_hblock hbx hsx hxm) (stmtAt_of_hblock hbw hsw hwm) hwdom hxd
      have hsplit : (H.evalOp e v).bind (extractPath · (j :: rp).reverse) =
          ((H.evalOp e v).bind (extractPath · rp.reverse)).bind (fieldOf j) := by
        simp only [List.reverse_cons, extractPath_append, Option.bind_assoc]
      rw [hsplit, ih, hu, ← hval]
      subst hj
      simp [extractSpec, hi]

/-! ## A forwarded load -/

/-- At a load the scan forwards, from the facts of its point: the load gives the value of the fact's operand, or of the field
    chain the planner proposed. -/
theorem hid_fwd {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {X : List (Nat × Nat)} {F : List Fact} (hP : hPre f = true)
    {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {v : Nat} {o : Operand} (hfwd : fwdAt c.structs f X F s = some (v, o))
    (ho : ∀ x, o = .var x → DomAt f.skel f.dom b k x) {e : HEnv} {st st' : H.State} {vals : List H.Val}
    (hpf : PointFacts c f b k e st) (hX : DefPoint (extractSpec c) f b k e st)
    (hF : FactsInv f c.structs b k e st F) (h : HStep c I e st s (.ok vals st')) :
    ∃ w, vals = [w] ∧ H.evalOp e o = some w := by
  obtain ⟨a, ty, r, off, n, hinst, hd, hacc, hh, hcase⟩ := fwdAt_spec hfwd
  obtain ⟨xa, rfl, hn, hsz, hn0, hlt⟩ := access_spec hacc
  have hxa : DomAt f.skel f.dom b k xa :=
    ops_dom hP hb hr hs (.var xa) (by rcases hinst with h | h <;> rw [h] <;> simp [HInst.ops, Inst.args]) xa rfl
  obtain ⟨blk', m, hrv, hrr, hxe, hdr, hdm⟩ := norm_sound hP hb hr hpf.dp hpf.pi hpf.ri normFuel xa r off hn hxa
  have hx' : H.evalOp e (.var xa) = some (.ptr blk' off) := by
    simp only [H.evalOp]
    rw [hxe, Nat.mod_eq_of_lt (by omega)]
  have hi : H.stepInst c I e st s.inst = .ok vals st' := by
    cases h with
    | ok hi => exact hi
    | alloca hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
    | objAlloc hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
    | malloc hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
  rcases hcase with ⟨φ, hfind, hval⟩ | ⟨x, φ, rfl, hφm, hfield⟩ | ⟨x, rfl, hagg⟩
  · have hat := List.find?_some hfind
    simp only [Fact.at, Bool.and_eq_true, beq_iff_eq] at hat
    obtain ⟨⟨hroot, hoff⟩, hty⟩ := hat
    obtain ⟨hW, -, hH⟩ := hF φ (List.mem_of_find?_eq_some hfind)
    obtain ⟨v', hv', hrd⟩ := hH blk' (by rw [hroot]; exact hrr)
    have hlen : φ.len = n := Option.some.inj (hW.2.1.symm.trans (by rw [hty]; exact hsz))
    rw [hoff, hty, hlen] at hrd
    exact ⟨v', load_of_reads hinst hh hsz hn0 hx' hrd hi, by rw [← hval]; exact hv'⟩
  · simp only [Fact.field, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfield
    obtain ⟨⟨⟨⟨hroot, hle⟩, hin⟩, hT⟩, hpath⟩ := hfield
    cases hp : fieldPath c.structs fieldFuel φ.ty (off - φ.off) ty with
    | none => simp [hp] at hpath
    | some p =>
      simp only [hp, Option.any_some] at hpath
      obtain ⟨hW, -, hH⟩ := hF φ hφm
      obtain ⟨v', hv', hrd⟩ := hH blk' (by rw [hroot]; exact hrr)
      obtain ⟨w, hwp, hwr⟩ := reads_field hT hW.2.1 hh hsz hp (by omega) hrd
      rw [show φ.off + (off - φ.off) = off by omega] at hwr
      have hc := chain_val hP hb hr hX φ.val p.reverse x hpath (fun _ => ho x rfl)
      rw [List.reverse_reverse, hv'] at hc
      have hw : H.evalOp e (.var x) = some w := by
        simp only [H.evalOp]
        rw [← hc]
        simpa using hwp
      exact ⟨w, load_of_reads hinst hh hsz hn0 hx' hwr hi, hw⟩
  · -- Reconstructed aggregate load: `x = agg.make ty args`, each field matching a fact in `F`.
    unfold aggMatch at hagg
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hagg
    obtain ⟨hnv, hagg⟩ := hagg
    cases hdx : defStmt f x with
    | none => simp [hdx] at hagg
    | some sx =>
      simp only [hdx] at hagg
      rcases hsd : sx.dsts with _ | ⟨⟨dx, tyx⟩, _ | ⟨_, _⟩⟩
      · simp [hsd] at hagg
      · cases hsx_i : sx.inst with
        | aggMake T args =>
          simp only [hsd, hsx_i, Bool.and_eq_true, beq_iff_eq] at hagg
          obtain ⟨⟨rfl, rfl⟩, hagg⟩ := hagg
          cases hfts : T.fieldTys c.structs with
          | none => simp [hfts] at hagg
          | some fts =>
            simp only [hfts] at hagg
            obtain ⟨ba, ka, blkx, hbx, hsx, hxm⟩ := defStmt_pos hP hdx
            have hsupp : (extractSpec c).supp sx = true := by simp [extractSpec, extractSupp, hsd, hsx_i]
            obtain ⟨-, u, hu, hval⟩ := hX ba ka blkx sx hbx hsx hsupp dx hxm (ho dx rfl)
            simp only [extractSpec, hsx_i, Option.map_eq_some_iff] at hval
            obtain ⟨vs, hmap, rfl⟩ := hval
            obtain ⟨x', w, n₀, hx_l, -, rfl, hsz', -, hagg_l⟩ := stepInst_load_ok hinst hh hi
            rw [hx'] at hx_l
            obtain rfl := Option.some.inj hx_l
            obtain rfl : n = n₀ := Option.some.inj (hsz.symm.trans hsz')
            obtain ⟨blk₂, o₂, m', hrange, hload⟩ := hagg_l hnv hn0
            obtain ⟨hrng, -⟩ := MemAvail.range_ptr hrange hn0
            obtain ⟨hb₂, ho₂⟩ : blk₂ = blk' ∧ o₂ = off := by simpa using hrng
            rw [hb₂, ho₂] at hload
            -- Show `st.loadTy c.structs blk' H.sizeFuel off T = some (.agg vs, _)`
            obtain ⟨fuel, hfuel⟩ : ∃ fuel, H.sizeFuel = fuel + 1 := ⟨H.sizeFuel - 1, by decide⟩
            have hfts_ht : ∀ ft ∈ fts, Ty.hType c.structs fuel ft = true := hType_fieldTys (by rwa [← hfuel]) hfts
            have hfield_load : ∀ (ft : Ty) (v : H.Val) (sz o' : Nat),
                Ty.hType c.structs fuel ft = true → H.sizeOf c.structs H.sizeFuel ft = some sz →
                Reads c.structs st blk' o' sz ft v → st.loadTy c.structs blk' fuel o' ft = some (v, sz) := by
              intro ft v sz o' hht hfsz hrd
              unfold Reads at hrd
              by_cases hfv : Ty.value ft = true
              · rw [ite_eq_left hfv] at hrd
                have h32 := MemAvail.sizeOf_value hfv (structs := c.structs)
                obtain rfl : sz = 32 := Option.some.inj (hfsz.symm.trans h32)
                cases ft <;> simp_all [Ty.value, H.State.loadTy]
              · rw [ite_eq_right hfv] at hrd
                obtain ⟨sz', hsz'⟩ := Ty.hType_sizeOf c.structs fuel ft hht
                have hsz_eq : sz' = sz := Option.some.inj ((sizeOf_mono c.structs fuel ft sz' H.sizeFuel (by omega) hsz').symm.trans hfsz)
                subst hsz_eq
                exact H.State.loadTy_of_cells c.structs st blk' fuel ft v sz' o' hht hsz' hrd.1 hrd.2
            have hfold : ∀ (args' : List AggArg) (fts' : List Ty) (vs' done : List H.Val) (acc_n : Nat),
                aggFieldsMatch c.structs F r (off + acc_n) args' fts' = true →
                args'.mapM (H.evalAggArg c e) = some vs' →
                (∀ ft ∈ fts', Ty.hType c.structs fuel ft = true) →
                ∃ m_tot, fts'.foldlM (fun (acc : List H.Val × Nat) t => do
                  let (v, m) ← st.loadTy c.structs blk' fuel (off + acc.2) t
                  return (acc.1 ++ [v], acc.2 + m)) (done, acc_n) = some (done ++ vs', m_tot) := by
              intro args'
              induction args' with
              | nil =>
                intro fts' vs' done acc_n hm hmp _
                cases fts' with
                | nil =>
                  simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmp
                  subst hmp
                  exact ⟨acc_n, by simp⟩
                | cons _ _ => simp [aggFieldsMatch] at hm
              | cons a' as' ih =>
                intro fts' vs' done acc_n hm hmp hht'
                cases fts' with
                | nil => cases a' <;> simp [aggFieldsMatch] at hm
                | cons ft' fts'' =>
                  cases a' with
                  | zero _ => simp [aggFieldsMatch] at hm
                  | op vo =>
                    simp only [aggFieldsMatch] at hm
                    cases hfsz : H.sizeOf c.structs H.sizeFuel ft' with
                    | none => simp [hfsz] at hm
                    | some sz =>
                      simp only [hfsz, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hm
                      obtain ⟨⟨φ, hφm, hat, hvo⟩, hrest⟩ := hm
                      simp only [Fact.at, Bool.and_eq_true, beq_iff_eq] at hat
                      obtain ⟨⟨hroot, hoff⟩, hty⟩ := hat
                      obtain ⟨hW, -, hH⟩ := hF φ hφm
                      obtain ⟨v', hv', hrd⟩ := hH blk' (by rw [hroot]; exact hrr)
                      have hlen : φ.len = sz := Option.some.inj (hW.2.1.symm.trans (by rw [hty]; exact hfsz))
                      rw [hoff, hty, hlen] at hrd
                      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
                        Option.pure_def, Option.some.injEq] at hmp
                      obtain ⟨v1, hv1, vs'', hmp', hvseq⟩ := hmp
                      subst hvseq
                      simp only [H.evalAggArg, ← hvo, hv', Option.some.injEq] at hv1
                      subst hv1
                      have hlt := hfield_load ft' v' sz (off + acc_n) (hht' ft' (List.mem_cons_self ..)) hfsz hrd
                      have ⟨m_tot, hih⟩ := ih fts'' vs'' (done ++ [v']) (acc_n + sz)
                        (by rwa [← Nat.add_assoc]) hmp' (fun t ht => hht' t (List.mem_cons_of_mem _ ht))
                      refine ⟨m_tot, ?_⟩
                      simp only [List.foldlM_cons, Option.bind_eq_bind, hlt, Option.bind_some, Option.pure_def]
                      simpa [List.append_assoc] using hih
            obtain ⟨m_tot, hm_tot⟩ := hfold args fts vs [] 0 (by simpa using hagg) hmap hfts_ht
            have hlt_agg : st.loadTy c.structs blk' H.sizeFuel off T = some (.agg vs, m_tot) := by
              cases T with
              | struct _ | array _ _ =>
                rw [hfuel]
                simp only [H.State.loadTy, hfts, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
                simp only [Option.bind_eq_bind, Option.pure_def, List.nil_append] at hm_tot
                rw [hm_tot]
                rfl
              | int _ | ptr _ | objRef _ | unit | enum _ | constRef _ => simp [Ty.fieldTys] at hfts
            have hw_eq : w = .agg vs := (Prod.mk.inj (Option.some.inj (hload.symm.trans hlt_agg))).1
            exact ⟨.agg vs, by rw [hw_eq], by simp [H.evalOp, hu]⟩
        | _ => simp [hsd, hsx_i] at hagg
      · simp [hsd] at hagg

/-- The scan's value for a load is in scope at the load when it is a variable no `extract_value` or `agg.make` defines:
    a fact's value is (`Fact.Scoped`), and a field's chain is the fact's value or an `extract_value`. -/
theorem fwd_dom {structs : List (String × List Ty)} {f : HFunc} {X : List (Nat × Nat)} {F : List Fact} {b k : Nat}
    {s : HStmt} {v y : Nat} (hfwd : fwdAt structs f X F s = some (v, .var y)) (hF : ∀ φ ∈ F, φ.Scoped f b k)
    (hy : ∀ s', defStmt f y = some s' → (∀ w j, s'.inst ≠ .extractConst (.var w) j) ∧ (∀ T args, s'.inst ≠ .aggMake T args)) :
    DomAt f.skel f.dom b k y := by
  obtain ⟨a, ty, r, off, n, -, -, -, -, hcase⟩ := fwdAt_spec hfwd
  rcases hcase with ⟨φ, hfind, hval⟩ | ⟨x, φ, hx, hφm, hfield⟩ | ⟨x, hx, hagg⟩
  · exact (hF φ (List.mem_of_find?_eq_some hfind)).2 y hval
  · obtain rfl : x = y := by cases hx; rfl
    simp only [Fact.field, Bool.and_eq_true] at hfield
    cases hp : fieldPath structs fieldFuel φ.ty (off - φ.off) ty with
    | none => simp [hp] at hfield
    | some p =>
      have hpath := hfield.2
      simp only [hp, Option.any_some] at hpath
      cases hrp : p.reverse with
      | nil =>
        simp only [hrp, chainTo, beq_iff_eq] at hpath
        exact (hF φ hφm).2 x hpath
      | cons j rp =>
        simp only [hrp, chainTo] at hpath
        cases hdx : defStmt f x with
        | none => simp [hdx] at hpath
        | some s' =>
          simp only [hdx] at hpath
          split at hpath
          · rename_i _ _ d w j' hd hi
            exact absurd hi ((hy s' hdx).1 w j')
          · cases hpath
  · obtain rfl : x = y := by cases hx; rfl
    unfold aggMatch at hagg
    simp only [Bool.and_eq_true] at hagg
    have hagg' := hagg.2
    cases hdx : defStmt f x with
    | none => simp [hdx] at hagg'
    | some s' =>
      simp only [hdx] at hagg'
      rcases hsd : s'.dsts with _ | ⟨⟨d, _⟩, _ | ⟨_, _⟩⟩
      · simp [hsd] at hagg'
      · cases hi : s'.inst with
        | aggMake T args => exact absurd hi ((hy s' hdx).2 T args)
        | _ => simp [hsd, hi] at hagg'
      · simp [hsd] at hagg'

/-! ## The client -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {P : Steps.NatMap Unit} {X : List (Nat × Nat)} {R : Entry}
  {L : List (Nat × Operand)}

/-- Each entry of `L` is located at its load's definition, with its value in scope there, and is a load the scan forwards, with
    the private roots `P` and the field values `X` proposes, to its value or to a variable whose own entry has its value. -/
def FwdWf (c : H.Ctx) (f : HFunc) (P : Steps.NatMap Unit) (X : List (Nat × Nat)) (R : Entry) (L : List (Nat × Operand)) :
    Prop :=
  LocatedDef f L ∧ ∀ v o, L.lookup v = some o → ∃ b k blk s o₀, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    fwdAt c.structs f X (factsAt R c.structs f P blk k) s = some (v, o₀) ∧
    (o₀ = o ∨ ∃ y, o₀ = .var y ∧ L.lookup y = some o)

/-- What the client carries at the point before statement `k` of block `b`. -/
def PointP (c : H.Ctx) (f : HFunc) (P : Steps.NatMap Unit) (R : Entry) (b k : Nat) (e : HEnv) (st : H.State) : Prop :=
  FrameP c f P b k e st ∧ DefPoint (extractSpec c) f b k e st ∧
    ∀ blk, f.block? b = some blk → FactsInv f c.structs b k e st (factsAt R c.structs f P blk k)

def bodyClient (hP : hPre f = true) (hok : PrivOk c.structs f P) (hW : FwdWf c f P X R L) :
    BodyClientV f L c I (SimInv.eqSubV c I) where
  P b k e st := PointP c f P R b k e st
  stepOk {b k blk s e e₁ st st' vals} hb hr hs _ hV hK hst hbv _ hadv := by
    obtain ⟨hfp, hdx, hF⟩ := hK
    refine ⟨hfp.step hP hok hb hr hs hV hst hbv hadv, ?_, fun blk' hb' => ?_⟩
    · exact DefFacts.defPoint_succ (st := st) hP hb hr hs hdx hbv (fun hsupp => (extractSpec c).run hsupp trivial hst)
    · obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
      rw [factsAt_succ hs]
      exact tr_inv hP hok hb hr hs (hfp.pf hV) hfp.priv hadv (hF blk hb) hst hbv
  stepCall {b k blk s e e₁ st st' g as vals} hb hr hs _ hV hK hsi hbv _ hadv hcf := by
    obtain ⟨hfp, hdx, hF⟩ := hK
    refine ⟨hfp.call hP hok hb hr hs hV hsi hbv hadv hcf, ?_, fun blk' hb' => ?_⟩
    · exact DefFacts.defPoint_succ hP hb hr hs hdx hbv (fun hsupp => by
        obtain ⟨t, ty, -, ⟨w, j, hi⟩ | ⟨T, args, hi⟩⟩ := extractSupp_inv hsupp <;> (rw [hi] at hsi; cases hsi))
    · obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
      rw [factsAt_succ hs]
      exact tr_call hP hok hb hs hsi (hfp.pf hV) hfp.priv hadv (hF blk hb) hbv hcf
  hidStep {b k blk s e e₁ st st' vals} hb hr hs hα hV hK hst hbv :=
    completes_of_idx hP hW.1.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨hfp, hdx, hF⟩ := hK
      obtain ⟨b₀, k₀, blk₀, s₀, o₀, hb₀, hs₀, hfwd, hch⟩ := hW.2 v o hl
      obtain ⟨a, ty, r, off, n, hinst, hd, -⟩ := fwdAt_spec hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs (mem_of_idx hj) hb₀ hs₀ (by simp [hd])
      obtain ⟨ba, ka, blka, sa, hba, hsa, hva, hoa⟩ := hW.1 v o hl
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs (mem_of_idx hj) hba hsa hva
      have hpf : PointFacts c f _ _ e st := hfp.pf hV
      rw [hd] at hj
      cases j with
      | succ j => simp at hj
      | zero =>
        rcases hch with rfl | ⟨y, rfl, hly⟩
        · obtain ⟨w, hvals, hw⟩ := hid_fwd hP hb hr hs hfwd hoa hpf hdx (hF _ hb) hst
          exact ⟨w, by simp [hvals], hw⟩
        · -- the scan's value is a forwarded load `y`, in scope at the load (no `extract_value` defines it), whose alias `o`
          -- holds its value
          have hdy := fwd_dom hfwd (fun φ hφ => (hF _ hb φ hφ).2.1) fun s' hds => by
            obtain ⟨by', ky, blky, sy, oy, hby, hsy, hfy, -⟩ := hW.2 y o hly
            obtain ⟨_, _, _, _, _, hiy, hdsy, -⟩ := fwdAt_spec hfy
            obtain ⟨bd, kd, blkd, hbd, hsd, hyd⟩ := defStmt_pos hP hds
            obtain ⟨-, -, -, rfl⟩ := same_stmt hP hbd hsd hyd hby hsy (by simp [hdsy])
            exact ⟨fun _ _ => by rcases hiy with h | h <;> rw [h] <;> simp,
                   fun _ _ => by rcases hiy with h | h <;> rw [h] <;> simp⟩
          obtain ⟨w, hvals, hw⟩ := hid_fwd hP hb hr hs hfwd (fun x hx => by cases hx; exact hdy) hpf hdx (hF _ hb) hst
          obtain ⟨w', hey, heo⟩ := hα y o hly hdy (LocatedDef.target hP hW.1 hly hb hr hdy)
          simp only [H.evalOp, hey, Option.some.injEq] at hw
          exact ⟨w, by simp [hvals], hw ▸ heo⟩
  hidCall {b k blk s e e₁ st g as vals} hb hr hs _ _ _ hsi hbv :=
    completes_of_idx hP hW.1.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨b₀, k₀, blk₀, s₀, o₀, hb₀, hs₀, hfwd, -⟩ := hW.2 v o hl
      obtain ⟨a, ty, r, off, n, hinst, hd, -⟩ := fwdAt_spec hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs (mem_of_idx hj) hb₀ hs₀ (by simp [hd])
      rcases hinst with h | h <;> rw [h] at hsi <;> cases hsi

def client (hP : hPre f = true) (hok : PrivOk c.structs f P) (hR : hintOk c.structs f P R = true)
    (hW : FwdWf c f P X R L) : ClientV f L c I (SimInv.eqSubV c I) where
  toBodyClientV := bodyClient hP hok hW
  Pb env st prev b := FrameB c f P env st prev ∧ DefBlk (extractSpec c) f env st prev ∧
    ∀ blk, f.block? b = some blk → ∀ φ ∈ EntryHint.get R b, φ.Wf f c.structs ∧ φ.Holds c.structs env st
  zero {env env₁ st prev b blk} hb hi _ _ hpb he :=
    ⟨hpb.1.zero hP hok hb hi he, DefFacts.defPoint_zero hP hb hi hpb.2.1 he, fun blk' hb' φ hφ => by
        obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
        have hbid : blk.id = b := by simpa using List.find?_some hb
        rw [factsAt_zero, hbid] at hφ
        obtain ⟨hWf, hH⟩ := hpb.2.2 blk hb φ hφ
        obtain ⟨hS, hrn, hvn⟩ :=
          entryOk_spec hP (EntryHint.hintOk_ok (hintOk_eq .. ▸ hR) (List.mem_of_find?_eq_some hb) φ (by rw [hbid]; exact hφ))
        rw [hbid] at hS
        exact ⟨hWf, hS, holds_enter he hrn hvn hH⟩⟩
  edge {b blk e st dest} hb hr _ _ hK hterm :=
    ⟨FrameB.edge hb hK.1, DefFacts.defPoint_edge hb hK.2.1, fun dblk hd φ hφ => by
      have hdid : dblk.id = dest := by simpa using List.find?_some hd
      have hbid : blk.id = b := by simpa using List.find?_some hb
      have hp : blk ∈ predsOf f dblk.id :=
        List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hb, by simpa [hdid] using stepTerm_goto hterm⟩
      have hex := EntryHint.hintOk_pred (hintOk_eq .. ▸ hR) (List.mem_of_find?_eq_some hd) hp (by rw [hbid]; exact hr) φ
        (by rw [hdid]; exact hφ)
      rw [exitOf_eq] at hex
      obtain ⟨hWf, -, hH⟩ := hK.2.2 blk hb φ hex
      exact ⟨hWf, hH⟩⟩
  init {blk args env st} hhead hp _ :=
    ⟨FrameB.init hP hok hp, (fun p hp' => by cases hp'), fun dblk _ φ hφ => by
      rw [EntryHint.hintOk_entry (hintOk_eq .. ▸ hR) hhead] at hφ
      cases hφ⟩

/-- A located list whose entries have the values of the scan's entries, or the values of the variables those are in the list
    (`StoFwd.resolve`), is well formed. -/
theorem fwdWf_chain {rm : Nat → Bool} (hP : hPre f = true) (hloc : LocatedDef f L)
    (hL : ∀ v o, L.lookup v = some o → ∃ o₀, (fwdOf c.structs f P X R rm).lookup v = some o₀ ∧
      (o₀ = o ∨ ∃ y, o₀ = .var y ∧ L.lookup y = some o)) : FwdWf c f P X R L :=
  ⟨hloc, fun v o hl => by
    obtain ⟨o₀, hl₀, hch⟩ := hL v o hl
    obtain ⟨b, k, blk, s, hb, hs, hf, -⟩ := fwdOf_mem hP (Steps.mem_of_lookup hl₀)
    exact ⟨b, k, blk, s, o₀, hb, hs, hf, hch⟩⟩

/-- The forwardable loads the scan lists, where each is located, are its own entries. -/
theorem fwdWf_of {rm : Nat → Bool} (hP : hPre f = true) (hloc : LocatedDef f (fwdOf c.structs f P X R rm)) :
    FwdWf c f P X R (fwdOf c.structs f P X R rm) :=
  fwdWf_chain hP hloc fun _ o hl => ⟨o, hl, .inl rfl⟩

/-- The aliases `L` of forwarded loads are a refinement at the relation that carries pointer validity. -/
theorem fwdSim (hP : hPre f = true) (hok : PrivOk c.structs f P) (hR : hintOk c.structs f P R = true)
    (hW : FwdWf c f P X R L) : FuncSimV c I (mapFunc L f) f :=
  aliasSimV_gen hP hW.1.located (hW.1.covered hP) (client hP hok hR hW)

end sim

end Fe.Sonatina.Stage3.Place.LsFwd
