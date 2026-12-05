import Fe.Sonatina.Stage3.Steps.LsDeadEnv

/-!
# What `deadOk` says of the statements (`s3/loops`, `load_store`, hop D2)

`kept_cases`: a statement of the input that is not a dead store is one of three kinds: it names no value of `D` (operands or
results); it is a root whose result is in `D`, with no operand in `D`; or it is an address statement with a base in `D`, all of
whose results are in `D`.  `usesOk` and `rootsOk` of `LsDead.deadOk` give this, with the uniqueness of definitions.
-/

namespace Fe.Sonatina.Stage3.Place.LsDeadStatic

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Stage3.Place.LsPlan Fe.Sonatina.Stage3.Place.LsDead Fe.Sonatina.Stage3.Place.LsAvail
open Fe.Sonatina.Stage3.Place.MemLeg

theorem mapM_immVal_imm : ∀ {idxs : List Operand} {vs : List H.Val}, idxs.mapM immVal = some vs →
    ∀ o ∈ idxs, ∃ b k, o = .imm b k
  | [], vs, _, o, ho => by cases ho
  | x :: xs, vs, h, o, ho => by
    rw [List.mapM_cons] at h
    cases x with
    | var y => simp [immVal] at h
    | imm b k =>
      rcases List.mem_cons.mp ho with rfl | ho
      · exact ⟨b, k, rfl⟩
      · cases hl : xs.mapM immVal with
        | none => simp [immVal, hl] at h
        | some ws => exact mapM_immVal_imm hl o ho

/-- The operands of an address statement with no base in `D` name no value of `D`. -/
theorem addr_ops_nonD {structs : List (String × List Ty)} {D : List Nat} {s : HStmt} {a : AddrStep}
    (ha : addrStep structs s = some a) (hb : a.base ∉ D) : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∉ D := by
  rcases addrStep_spec ha with ⟨-, ⟨b, τ, idxs, d, hinst, rfl, hg⟩ | ⟨op, x, ty, hinst, rfl, hop⟩⟩
  · intro o ho y hy
    rw [hinst] at ho
    simp only [HInst.ops, List.mem_cons] at ho
    rcases ho with rfl | ho
    · simp only [Operand.ids, List.mem_singleton] at hy
      subst hy
      exact hb
    · unfold gepImm at hg
      cases hm : idxs.mapM immVal with
      | none => simp [hm] at hg
      | some vs =>
        obtain ⟨b', k', rfl⟩ := mapM_immVal_imm hm o ho
        simp [Operand.ids] at hy
  · intro o ho y hy
    rw [hinst] at ho
    simp only [HInst.ops, Inst.args, List.mem_singleton] at ho
    subst ho
    simp only [Operand.ids, List.mem_singleton] at hy
    subst hy
    exact hb

theorem not_of_any_false {D : List Nat} {os : List Operand} (h : os.any (inD D) = false) :
    ∀ o ∈ os, ∀ x ∈ o.ids, x ∉ D := by
  intro o ho x hx hxD
  rw [List.any_eq_false] at h
  have := h o ho
  cases o with
  | imm _ _ => simp [Operand.ids] at hx
  | var y =>
    simp only [Operand.ids, List.mem_singleton] at hx
    subst hx
    simp only [inD, List.contains_iff_mem, Bool.not_eq_true] at this
    exact this hxD

theorem inD_false_ids {D : List Nat} {o : Operand} (h : inD D o = false) : ∀ x ∈ o.ids, x ∉ D := by
  intro x hx hxD
  cases o with
  | imm _ _ => simp [Operand.ids] at hx
  | var y =>
    simp only [Operand.ids, List.mem_singleton] at hx
    subst hx
    simp [inD, List.contains_iff_mem, hxD] at h

theorem stmtUseOk_addr {structs : List (String × List Ty)} {D : List Nat} {s : HStmt} {a : AddrStep}
    (ha : addrStep structs s = some a) (h : stmtUseOk structs D s = true) (hb : a.base ∈ D) :
    ∀ d ∈ s.dsts, d.1 ∈ D := by
  unfold stmtUseOk at h
  rw [ha] at h
  have : s.dsts.all (fun d => D.contains d.1) = true := by
    cases a <;> simp_all [AddrStep.base] <;> assumption
  intro d hd
  simpa [List.contains_iff_mem] using List.all_eq_true.mp this d hd

/-- A statement of the input that is not a dead store. -/
theorem kept_cases {structs : List (String × List Ty)} {f : HFunc} {D : List Nat} (hP : hPre f = true)
    (hU : usesOk structs D f = true) (hR : rootsOk structs f D = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hnd : isDeadStore D s = false) :
    ((∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∉ D) ∧ ∀ d ∈ s.dsts, d.1 ∉ D) ∨
    (isRoot s = true ∧ (∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∉ D) ∧ ∀ d ∈ s.dsts, d.1 ∈ D) ∨
    ∃ a, addrStep structs s = some a ∧ a.base ∈ D ∧ ∀ d ∈ s.dsts, d.1 ∈ D := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have hsm : s ∈ blk.body := List.mem_of_getElem? hs
  have huse : stmtUseOk structs D s = true := by
    unfold usesOk at hU
    simp only [Bool.and_eq_true, List.all_eq_true] at hU
    exact (hU blk hmem).1.2 s hsm
  -- a result in `D` is the result of a root or of an address statement of a base in `D`
  have hres : ∀ d ∈ s.dsts, d.1 ∈ D → isRoot s = true ∨ ∃ a, addrStep structs s = some a ∧ a.base ∈ D := by
    intro d hd hdD
    have hdm : d.1 ∈ s.dsts.map (·.1) := List.mem_map.mpr ⟨d, hd, rfl⟩
    have hdef := defStmt_of_pos hP hb hs hdm
    have := List.all_eq_true.mp hR d.1 hdD
    rw [hdef] at this
    simp only [Bool.or_eq_true] at this
    rcases this with h | h
    · exact .inl h
    · cases ha : addrStep structs s with
      | none => simp [ha] at h
      | some a =>
        simp only [ha] at h
        refine .inr ⟨a, rfl, ?_⟩
        cases a <;> simpa [AddrStep.base] using h
  cases ha : addrStep structs s with
  | some a =>
    by_cases hbase : a.base ∈ D
    · right; right
      exact ⟨a, rfl, hbase, stmtUseOk_addr ha huse hbase⟩
    · left
      refine ⟨addr_ops_nonD ha hbase, fun d hd hdD => ?_⟩
      rcases hres d hd hdD with hr | ⟨a', ha', hb'⟩
      · rcases addrStep_spec ha with ⟨-, ⟨_, _, _, _, hinst, -⟩ | ⟨_, _, _, hinst, -⟩⟩ <;>
          simp [isRoot, hinst] at hr
      · rw [ha] at ha'
        obtain rfl := Option.some.inj ha'
        exact hbase hb'
  | none =>
    unfold stmtUseOk at huse
    simp only [ha] at huse
    have hops : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∉ D := by
      cases hinst : s.inst with
      | base i =>
        cases i with
        | mstore a v ty =>
          rw [hinst] at huse
          have hv : inD D v = false := by simpa using huse
          have ha' : inD D a = false := by
            unfold isDeadStore at hnd
            rw [hinst] at hnd
            simpa using hnd
          intro o ho
          simp only [HInst.ops, Inst.args, List.mem_cons, List.mem_nil_iff, or_false] at ho
          rcases ho with rfl | rfl
          · exact inD_false_ids ha'
          · exact inD_false_ids hv
        | _ => rw [hinst] at huse; exact not_of_any_false (by simpa using huse)
      | _ => rw [hinst] at huse; exact not_of_any_false (by simpa using huse)
    by_cases hdD : ∃ d ∈ s.dsts, d.1 ∈ D
    · obtain ⟨d, hd, hdD'⟩ := hdD
      rcases hres d hd hdD' with hr | ⟨a', ha', -⟩
      · right; left
        refine ⟨hr, hops, fun d' hd' => ?_⟩
        obtain ⟨d₀, hd₀⟩ := isRoot_dsts hr
        rw [hd₀] at hd hd'
        simp only [List.mem_singleton] at hd hd'
        subst hd; subst hd'
        exact hdD'
      · rw [ha] at ha'; cases ha'
    · left
      refine ⟨hops, fun d hd hdD' => hdD ⟨d, hd, hdD'⟩⟩

end Fe.Sonatina.Stage3.Place.LsDeadStatic
