import Fe.Sonatina.Stage3.Steps.ConstDataAlloc

/-!
# The table lookup (`s3/constdata`, `Table`)

A scalar `const.load` at a variable index of a small table whose words are no progression is lowered to the indicator sum
`c0 + Σ_{k ≥ 1} (x == k) * (w_k - c0)`: for each element `k ≥ 1` the statements `e = eq x k; z = zext e i256; m = mul z δ_k; a = add acc m`,
`acc` the sum so far (`c0` for the first), all mod `2^256`.  `tblAcc` is the value of the chain, `tblAcc_spec` what it is: the word of the
element at the index, for an index in range.  `matchTable_run` runs the chain; `table_sim` is the simulation, after `affine_sim`'s: the input
is `ub` for an index past the table (the pin), else loads the element's word.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a

/-! ## The value of the chain -/

/-- The word of an integer leaf. -/
def leafWord : GInit → Nat
  | .int n => wrap 256 n
  | _ => 0

/-- The word the sum adds for the element `v` when the index is that element: its difference from the first word, mod `M`. -/
def tblDelta (M c0 v : Nat) : Nat := (v + M - c0) % M

/-- The sum after the elements `ws` (the words from index `k` on), from the sum `s` so far, at the index word `w`. -/
def tblAcc (M c0 : Nat) : Nat → List Nat → Nat → Nat → Nat
  | _, [], s, _ => s
  | k, v :: rest, s, w => tblAcc M c0 (k + 1) rest ((s + (if w = k then tblDelta M c0 v else 0)) % M) w

theorem tblAcc_spec (M c0 : Nat) (hM : 0 < M) :
    ∀ (rest : List Nat) (k s w : Nat), s < M → tblAcc M c0 k rest s w =
      (s + if k ≤ w ∧ w - k < rest.length then tblDelta M c0 (rest.getD (w - k) 0) else 0) % M
  | [], k, s, w, hs => by
    simp [tblAcc, Nat.mod_eq_of_lt hs]
  | v :: rest, k, s, w, hs => by
    simp only [tblAcc]
    have hlt : (s + if w = k then tblDelta M c0 v else 0) % M < M := Nat.mod_lt _ hM
    rw [tblAcc_spec M c0 hM rest (k + 1) _ w hlt, List.length_cons]
    by_cases h1 : w = k
    · subst h1
      have : ¬ (w + 1 ≤ w) := by omega
      simp [this, tblDelta, List.getD]
    · by_cases h2 : k ≤ w
      · have h3 : k + 1 ≤ w := by omega
        have e1 : w - (k + 1) = w - k - 1 := by omega
        have e2 : w - k = (w - k - 1) + 1 := by omega
        by_cases h4 : w - k < rest.length + 1
        · have h5 : w - k - 1 < rest.length := by omega
          rw [if_neg h1, if_pos ⟨h3, by omega⟩, if_pos ⟨h2, h4⟩, e1, e2, List.getD_cons_succ]
          simp [Nat.add_mod_mod]
        · have h5 : ¬ (w - k - 1 < rest.length) := by omega
          rw [if_neg h1, if_neg (fun h => h5 (by omega)), if_neg (fun h => h4 h.2)]
          simp [Nat.add_mod_mod]
      · have h3 : ¬ (k + 1 ≤ w) := by omega
        rw [if_neg h1, if_neg (fun h => h3 h.1), if_neg (fun h => h2 h.1)]
        simp [Nat.add_mod_mod]

theorem tblDelta_add (M c0 v : Nat) (hc : c0 < M) (hv : v < M) : (c0 + tblDelta M c0 v) % M = v := by
  unfold tblDelta
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : c0 + (v + M - c0) = v + M := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

/-! ## The statements of one term -/

section run

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

theorem table_eq_step {e : HEnv} {σ : H.State} {x k : Nat} {xv : H.Val} (hx : e[x]? = some xv) (hxw : IsW256 xv) :
    H.stepInst c I e σ (.base (.cmp .eq (.var x) (.imm 256 k))) = .ok [.int 1 (if σ.word xv = k then 1 else 0)] σ := by
  rcases hxw with ⟨y, rfl⟩ | ⟨b, o, rfl⟩
  · by_cases hyk : y = k <;> simp [H.stepInst, H.evalOp, hx, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, CmpOp.eval, hyk]
  · by_cases hyk : σ.word (.ptr b o) = k <;>
      simp [H.stepInst, H.evalOp, hx, H.Val.isScalar, H.Val.bits, H.State.word, H.Val.word, CmpOp.eval] at hyk ⊢ <;>
      simp [hyk]

theorem table_zext_step {e : HEnv} {σ : H.State} {e1 b : Nat} (he : e[e1]? = some (.int 1 b)) (hb : b < 2) :
    H.stepInst c I e σ (.base (.cast .zext (.var e1) (.int 256))) = .ok [.int 256 b] σ := by
  have hb' : wrap 256 (b : Int) = b := wrap_natCast_lt (by omega)
  have h256 : 256 ∈ widths := by simp [widths]
  simp [H.stepInst, H.evalOp, he, H.Val.isScalar, H.castVal, H.Ty.value, H.State.word, H.Val.word, CastOp.eval, hb', Ty.bits, h256]

/-- The four statements of one term: the index's word is `k` or not, and the sum grows by `δ` or not. -/
theorem table_term_run {e : HEnv} {σ : H.State} {x e1 z m a k δ s : Nat} {xv : H.Val} {acc : Operand} {rest : List HStmt}
    {o : BOut H.Val H.State H.Outcome} (hx : e[x]? = some xv) (hxw : IsW256 xv) (hacc : H.evalOp e acc = some (.int 256 s))
    (hs : s < 2 ^ 256) (hδ : δ < 2 ^ 256) (hn : [e1, z, m, a].Nodup) (hxn : x ∉ [e1, z, m, a])
    (haccn : ∀ y, acc = .var y → y ∉ [e1, z, m, a])
    (h : ExecBodyO (HLang c I) C e
      (⟨[(e1, .int 1)], .base (.cmp .eq (.var x) (.imm 256 k))⟩ :: ⟨[(z, .int 256)], .base (.cast .zext (.var e1) (.int 256))⟩ ::
        ⟨[(m, .int 256)], .base (.bin .mul (.var z) (.imm 256 δ))⟩ :: ⟨[(a, .int 256)], .base (.bin .add acc (.var m))⟩ :: rest) σ o) :
    ExecBodyO (HLang c I) C
      ((((e.insert e1 (.int 1 (if σ.word xv = k then 1 else 0))).insert z (.int 256 (if σ.word xv = k then 1 else 0))).insert m
        (.int 256 (if σ.word xv = k then δ else 0))).insert a (.int 256 ((s + if σ.word xv = k then δ else 0) % 2 ^ 256))) rest σ o := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hn hxn
  obtain ⟨⟨he1z, he1m, he1a⟩, ⟨hzm, hza⟩, hma⟩ := hn
  have hb2 : (if σ.word xv = k then 1 else 0) < 2 := by split <;> omega
  have hbδ : (if σ.word xv = k then 1 else 0) * δ = (if σ.word xv = k then δ else 0) := by split <;> simp
  have hbM : (if σ.word xv = k then δ else 0) < 2 ^ 256 := by split <;> omega
  -- eq
  obtain ⟨vals1, σ1, E1, hi1, hbd1, h1⟩ := exec_stmt_ok (c := c) (I := I) (C := C)
    (s := ⟨[(e1, .int 1)], .base (.cmp .eq (.var x) (.imm 256 k))⟩) (by simp) (by simp) (by simp)
    (.inl ⟨_, _, table_eq_step hx hxw⟩) h
  rw [table_eq_step hx hxw] at hi1
  simp only [IRes.ok.injEq] at hi1
  obtain ⟨rfl, rfl⟩ := hi1
  have hE1 : H.bindVals c.structs e [(e1, .int 1)] [.int 1 (if σ.word xv = k then 1 else 0)] = some E1 := hbd1
  rw [bindVals_single_fitsIn (by simpa [H.Val.fitsIn] using hb2)] at hE1
  cases hE1
  -- zext
  have hz1 : (e.insert e1 (.int 1 (if σ.word xv = k then 1 else 0)))[e1]? = some (.int 1 (if σ.word xv = k then 1 else 0)) := ins_eq
  obtain ⟨vals2, σ2, E2, hi2, hbd2, h2⟩ := exec_stmt_ok (c := c) (I := I) (C := C)
    (s := ⟨[(z, .int 256)], .base (.cast .zext (.var e1) (.int 256))⟩) (by simp) (by simp) (by simp)
    (.inl ⟨_, _, table_zext_step hz1 hb2⟩) h1
  rw [table_zext_step hz1 hb2] at hi2
  simp only [IRes.ok.injEq] at hi2
  obtain ⟨rfl, rfl⟩ := hi2
  have hE2 : H.bindVals c.structs _ [(z, .int 256)] [.int 256 (if σ.word xv = k then 1 else 0)] = some E2 := hbd2
  rw [bindVals_single_fitsIn (by simp [H.Val.fitsIn]; omega)] at hE2
  cases hE2
  -- mul
  have hmz : H.evalOp ((e.insert e1 (.int 1 (if σ.word xv = k then 1 else 0))).insert z (.int 256 (if σ.word xv = k then 1 else 0)))
      (.var z) = some (.int 256 (if σ.word xv = k then 1 else 0)) := ins_eq
  have hmi : H.evalOp ((e.insert e1 (.int 1 (if σ.word xv = k then 1 else 0))).insert z (.int 256 (if σ.word xv = k then 1 else 0)))
      (.imm 256 δ) = some (.int 256 δ) := rfl
  have hmul := stepInst_bin256 (c := c) (I := I) (st := σ) (op := .mul) rfl hmz hmi
  rw [eval_mul256, hbδ, Nat.mod_eq_of_lt hbM] at hmul
  obtain ⟨vals3, σ3, E3, hi3, hbd3, h3⟩ := exec_stmt_ok (c := c) (I := I) (C := C)
    (s := ⟨[(m, .int 256)], .base (.bin .mul (.var z) (.imm 256 δ))⟩) (by simp) (by simp) (by simp) (.inl ⟨_, _, hmul⟩) h2
  rw [hmul] at hi3
  simp only [IRes.ok.injEq] at hi3
  obtain ⟨rfl, rfl⟩ := hi3
  have hE3 : H.bindVals c.structs _ [(m, .int 256)] [.int 256 (if σ.word xv = k then δ else 0)] = some E3 := hbd3
  rw [bindVals_single_fitsIn (by simpa [H.Val.fitsIn] using hbM)] at hE3
  cases hE3
  -- add
  have hacc3 : H.evalOp (((e.insert e1 (.int 1 (if σ.word xv = k then 1 else 0))).insert z (.int 256 (if σ.word xv = k then 1 else 0))).insert m
      (.int 256 (if σ.word xv = k then δ else 0))) acc = some (.int 256 s) := by
    cases acc with
    | imm b v => simpa [H.evalOp] using hacc
    | var y =>
      have hy := haccn y rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      simp only [H.evalOp] at hacc ⊢
      rw [ins_ne (Ne.symm hy.2.2.1), ins_ne (Ne.symm hy.2.1), ins_ne (Ne.symm hy.1)]
      exact hacc
  have hmm : H.evalOp (((e.insert e1 (.int 1 (if σ.word xv = k then 1 else 0))).insert z (.int 256 (if σ.word xv = k then 1 else 0))).insert m
      (.int 256 (if σ.word xv = k then δ else 0))) (.var m) = some (.int 256 (if σ.word xv = k then δ else 0)) := ins_eq
  have hadd := stepInst_bin256 (c := c) (I := I) (st := σ) (op := .add) rfl hacc3 hmm
  rw [eval_add256] at hadd
  obtain ⟨vals4, σ4, E4, hi4, hbd4, h4⟩ := exec_stmt_ok (c := c) (I := I) (C := C)
    (s := ⟨[(a, .int 256)], .base (.bin .add acc (.var m))⟩) (by simp) (by simp) (by simp) (.inl ⟨_, _, hadd⟩) h3
  rw [hadd] at hi4
  simp only [IRes.ok.injEq] at hi4
  obtain ⟨rfl, rfl⟩ := hi4
  have hE4 : H.bindVals c.structs _ [(a, .int 256)] [.int 256 ((s + if σ.word xv = k then δ else 0) % 2 ^ 256)] = some E4 := hbd4
  rw [bindVals_single_fitsIn (by simpa [H.Val.fitsIn] using Nat.mod_lt _ (by positivity))] at hE4
  cases hE4
  exact h4

/-- What a run of a part of the chain gives: the environment after it, the rest of the output, the operand's value, and that only the
    ids the walk took (in `O`, new to its table) changed; the operand is one of them or an id taken before. -/
def TblOut {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} (fx : Fx) (key : Nat) (st st' : St) (bo' : List HStmt)
    (r : Operand) (v : H.Val) (e : HEnv) (σ : H.State) (o' : BOut H.Val H.State H.Outcome) : Prop :=
  ∃ (e₁ : HEnv) (O : List Nat), ExecBodyO (HLang c' I) C' e₁ bo' σ o' ∧ H.evalOp e₁ r = some v ∧
    st'.owned = O.map (·, key) ++ st.owned ∧ (∀ x ∈ O, x ∉ st.owned.map (·.1)) ∧ (∀ x, x ∉ O → e₁[x]? = e[x]?) ∧
    (∀ x ∈ O, fx.fresh x = true) ∧ st' = { st with owned := st'.owned } ∧ (∀ y, r = .var y → y ∈ O ∨ y ∈ st.ids)

/-- The chain of the output runs and gives the sum: `tblAcc`. -/
theorem matchTable_run {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {fx : Fx} {key x c0 : Nat}
    (hxF : fx.fresh x = false) :
    ∀ (items : List GInit) (k : Nat) (acc : Operand) (st st' : St) (bo bo' : List HStmt) (r : Operand) (s : Nat) (xv : H.Val)
      (e : HEnv) (σ : H.State) (o' : BOut H.Val H.State H.Outcome),
      matchTable fx key x c0 k items acc st bo = .ok (r, st', bo') → H.evalOp e acc = some (.int 256 s) → s < 2 ^ 256 →
      e[x]? = some xv → IsW256 xv → (∀ y, acc = .var y → y ∈ st.ids) → ExecBodyO (HLang c' I) C' e bo σ o' →
      TblOut (c' := c') (I := I) (C' := C') fx key st st' bo' r
        (.int 256 (tblAcc (2 ^ 256) c0 k (items.map leafWord) s (σ.word xv))) e σ o'
  | [], k, acc, st, st', bo, bo', r, s, xv, e, σ, o', hm, hacc, hs, hx, hxw, hids, h => by
    simp only [matchTable, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨e, [], h, by simpa [tblAcc] using hacc, by simp, fun y hy => by simp at hy, fun _ _ => rfl,
      fun y hy => by simp at hy, rfl, fun y hy => Or.inr (hids y hy)⟩
  | .int n :: rest, k, acc, st, st', bo, bo', r, s, xv, e, σ, o', hm, hacc, hs, hx, hxw, hids, h => by
    unfold matchTable at hm
    split at hm
    · next e1 x' k' z e1' m z' δ a acc' m' bo1 =>
      cases hcl : st.claim key [e1, z, m, a] with
      | none => simp [hcl] at hm
      | some st1 =>
        simp only [hcl] at hm
        split at hm
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hc
          obtain ⟨hx', hk', he', hz', hm', hacc', hfit, hδ, hfe, hfz, hfm, hfa⟩ := hc
          subst x' k' e1' z' m' acc'
          obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
          subst hst1
          have hnd : [e1, z, m, a].Nodup := distinct_nodup hdist
          have haccn : ∀ y, acc = .var y → y ∉ [e1, z, m, a] := fun y hy hmem => hnew y hmem (hids y hy)
          have hxn : x ∉ [e1, z, m, a] := by
            intro hmem
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl <;> simp_all
          have hδM : δ < 2 ^ 256 := by rw [hδ]; exact Nat.mod_lt _ (by positivity)
          have hrun := table_term_run hx hxw hacc hs hδM hnd hxn haccn h
          obtain ⟨E4, hE4⟩ : ∃ E4 : HEnv, E4 = ((((e.insert e1 (.int 1 (if σ.word xv = k then 1 else 0))).insert z
              (.int 256 (if σ.word xv = k then 1 else 0))).insert m (.int 256 (if σ.word xv = k then δ else 0))).insert a
              (.int 256 ((s + if σ.word xv = k then δ else 0) % 2 ^ 256))) := ⟨_, rfl⟩
          rw [← hE4] at hrun
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd hxn
          have hE4a : E4[a]? = some (.int 256 ((s + if σ.word xv = k then δ else 0) % 2 ^ 256)) := by rw [hE4]; exact ins_eq
          have hE4x : E4[x]? = some xv := by
            rw [hE4, ins_ne (Ne.symm hxn.2.2.2), ins_ne (Ne.symm hxn.2.2.1), ins_ne (Ne.symm hxn.2.1), ins_ne (Ne.symm hxn.1)]
            exact hx
          have hE4o : ∀ y, y ∉ [e1, z, m, a] → E4[y]? = e[y]? := by
            intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
            rw [hE4, ins_ne (Ne.symm hy.2.2.2), ins_ne (Ne.symm hy.2.2.1), ins_ne (Ne.symm hy.2.1), ins_ne (Ne.symm hy.1)]
          have hids' : ∀ y, Operand.var a = .var y → y ∈ ({ st with owned := [e1, z, m, a].map (·, key) ++ st.owned } : St).ids := by
            intro y hy
            cases hy
            simp [St.ids]
          obtain ⟨e₁, O', hrun', hev, how, hnin, hag, hfr, hst, hres⟩ := matchTable_run hxF rest (k + 1) (.var a) _ st' bo1 bo' r
            ((s + if σ.word xv = k then δ else 0) % 2 ^ 256) xv E4 σ o' hm hE4a (Nat.mod_lt _ (by positivity)) hE4x hxw hids' hrun
          have hval : tblAcc (2 ^ 256) c0 k ((GInit.int n :: rest).map leafWord) s (σ.word xv) =
              tblAcc (2 ^ 256) c0 (k + 1) (rest.map leafWord) ((s + if σ.word xv = k then δ else 0) % 2 ^ 256) (σ.word xv) := by
            simp only [List.map_cons, leafWord, tblAcc, tblDelta, hδ]
          refine ⟨e₁, O' ++ [e1, z, m, a], hrun', by rw [hval]; exact hev, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [how]
            simp [List.map_append, List.append_assoc]
          · intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · intro hmem
              refine hnin y hy ?_
              simp only [List.map_append, List.mem_append]
              exact Or.inr hmem
            · exact hnew y (by simpa using hy)
          · intro y hy
            rw [hag y (fun h' => hy (List.mem_append_left _ h')), hE4o y (fun h' => hy (List.mem_append_right _ h'))]
          · intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact hfr y hy
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl <;> assumption
          · exact hst
          · intro y hy
            rcases hres y hy with h1 | h1
            · exact Or.inl (List.mem_append_left _ h1)
            · simp only [St.ids, List.map_append, List.mem_append, List.map_map] at h1
              rcases h1 with h1 | h1
              · exact Or.inl (List.mem_append_right _ (by simpa using h1))
              · exact Or.inr h1
        · cases hm
    · cases hm
  | .array _ :: _, k, acc, st, st', bo, bo', r, s, xv, e, σ, o', hm, hacc, hs, hx, hxw, hids, h => by
    simp [matchTable] at hm
  | .struct _ :: _, k, acc, st, st', bo, bo', r, s, xv, e, σ, o', hm, hacc, hs, hx, hxw, hids, h => by
    simp [matchTable] at hm

end run

/-! ## The simulation -/

section sim

variable {fx : Fx} {S' : HSection} {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang S'.ctx I)} {S st st' : St}

/-- The table lookup against the input's `const.load` of the element at a variable index (the pin). -/
theorem table_sim {x d : Nat} {o : COrigin} {bo rest : List HStmt} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    {o' : BOut H.Val H.State H.Outcome} (hspec : stepLoadTable fx st d (.int 256) o bo = .ok (st', rest))
    (hox : originOf st (.var x) = some o) (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st)
    (hokn : WalkOk fx S st') (hsg : SecGood S'.ctx c fx.cx) (hv : ∃ v, e[x]? = some v)
    (h : ExecBodyO (HLang S'.ctx I) C' e' bo σ' o') :
    StepOut fx S'.ctx c I C' S st' e σ ⟨[(d, .int 256)], .constLoad (.int 256) (.var x)⟩ ρ rest o' := by
  obtain ⟨g, p, xi, gl, n₀, item, items, r, st1, -, hoty, hroot, hpin, hdyn, hgl, hpath, hfit, hnk, hm, hst'⟩ :=
    stepLoadTable_spec hspec
  have hS : S.org.lookup x = some o := hok.orgExt x o (originOf_lookup hox)
  obtain ⟨v, hxv⟩ := hv
  obtain ⟨g', P, hvv, -, hpinOk, -⟩ := hinv.org x o hS (originOf_guard hox) v hxv
  rw [hoty] at hvv
  subst hvv
  obtain ⟨hgg, xi', w', v', hd', hx', hW, hP⟩ := hpinOk p [] hpin
  rw [hdyn] at hd'
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hd'
  obtain ⟨rfl, -⟩ := hd'
  obtain rfl := hgg g hroot
  rw [List.append_nil] at hP
  subst hP
  have hxF : fx.fresh xi = false := hok.final.dynOk x o hS (xi, 1) (by simp [hdyn])
  have hcd : Ty.constData c.structs sizeFuel (.int 256) = true := constData_int (by simp [widths])
  have hgl' : c.global? g' = some gl := by rw [H.Ctx.global?, ← hsg.cxGlobals]; exact hgl
  rw [hsg.cxStructs] at hpath
  obtain ⟨⟨O, hst1, hf, hnd, hr⟩, hsuf, hits⟩ := matchTable_state _ _ _ _ _ _ _ _ hm
  by_cases hw : σ'.word v' < items.length + 2
  · have hw' : σ'.word v' < (GInit.int n₀ :: item :: items).length := by simp; omega
    have hpl : evalConstPath c.structs gl.ty gl.init (p ++ [σ'.word v']) = .ok (.int 256) (GInit.int n₀ :: item :: items)[σ'.word v'] := by
      rw [evalConstPath_append, hpath]
      simp [CPathRes.andThen, evalConstPath, hw]
    obtain ⟨n_w, hnw, hfnw⟩ : ∃ n_w : Int, (GInit.int n₀ :: item :: items)[σ'.word v'] = .int n_w ∧ intFits 256 n_w = true := by
      rcases Nat.eq_zero_or_pos (σ'.word v') with h0 | hpos
      · exact ⟨n₀, by simp [h0], hfit⟩
      · obtain ⟨w', hw''⟩ : ∃ w', σ'.word v' = w' + 1 := ⟨σ'.word v' - 1, by omega⟩
        have hmem : (item :: items)[w']'(by simp at hw ⊢; omega) ∈ item :: items := List.getElem_mem _
        obtain ⟨n, hn, hfn⟩ := hits _ hmem
        exact ⟨n, by simp [hw'', hn], hfn⟩
    rw [hnw] at hpl
    have hval := ginitToVal_int (structs := c.structs) (f := sizeFuel) (bits := 256) (by simp [widths]) hfnw
    have hstep := stepInst_constLoad_ok (I := I) (σ := σ) hxv hcd hgl' hpl hval
    have hc0 : wrap 256 n₀ < 2 ^ 256 := wrap_lt_pow 256 n₀
    have hacc : H.evalOp e' (.imm 256 (wrap 256 n₀)) = some (.int 256 (wrap 256 n₀)) := rfl
    obtain ⟨e₁, O', hrun, hev, how, hnin, hag, hfr, hstx, hres⟩ := matchTable_run hxF (item :: items) 1 (.imm 256 (wrap 256 n₀)) st st1 bo
      rest (.var r) (wrap 256 n₀) v' e' σ' o' hm hacc hc0 hx' hW (fun y hy => by cases hy) h
    have hsum : tblAcc (2 ^ 256) (wrap 256 n₀) 1 ((item :: items).map leafWord) (wrap 256 n₀) (σ'.word v') = wrap 256 n_w := by
      rw [tblAcc_spec (2 ^ 256) _ (by positivity) _ 1 _ _ hc0]
      rcases Nat.eq_zero_or_pos (σ'.word v') with h0 | hpos
      · have hn : n_w = n₀ := by
          have := hnw
          simp only [h0, List.getElem_cons_zero, GInit.int.injEq] at this
          exact this.symm
        simp [h0, hn]
        exact hc0
      · obtain ⟨w', hw''⟩ : ∃ w', σ'.word v' = w' + 1 := ⟨σ'.word v' - 1, by omega⟩
        have hlen : σ'.word v' - 1 < ((item :: items).map leafWord).length := by simp at hw ⊢; omega
        have hget : ((item :: items).map leafWord).getD (σ'.word v' - 1) 0 = wrap 256 n_w := by
          have h1 : (GInit.int n₀ :: item :: items)[σ'.word v'] = (item :: items)[σ'.word v' - 1]'(by simp at hw ⊢; omega) := by
            simp [hw'']
          rw [h1] at hnw
          rw [List.getD_eq_getElem _ _ hlen, List.getElem_map]
          simp only [hnw, leafWord]
        rw [if_pos ⟨by omega, hlen⟩, hget]
        exact tblDelta_add (2 ^ 256) _ _ hc0 (wrap_lt_pow 256 n_w)
    rw [hsum] at hev
    subst hst1 hst'
    refine .inr (.inr ⟨[.int 256 (wrap 256 n_w)], σ, e.insert d (.int 256 (wrap 256 n_w)), e₁, ρ, σ', .ok hstep,
      bindVals_single_fitsIn (by simpa [H.Val.fitsIn] using wrap_lt_pow 256 n_w), InjW.le_refl ρ, ?_, hrun⟩)
    refine (Inv.sub_window (N := O') (key := d) (r := .var r) hinv hok.final hfr (fun y hy => ?_) hag
      (hokn.subExt d (.var r) (by simp [List.lookup])) (fun v'' hv'' => ?_) (InjW.le_refl ρ) hinv.rel ?_ hok.fzFresh
      (H.State.Ext.refl σ') (fun ty o ha => by
        rw [hokn.aggNone' (op := .var r) (by simp [List.lookup]) hnk rfl] at ha; cases ha)).lin_eq rfl rfl rfl
    · refine hokn.ownedExt (y, d) ?_
      show (y, d) ∈ ({ st with owned := O.map (·, d) ++ st.owned } : St).owned
      rw [how]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
    · rw [hev] at hv''
      cases hv''
      exact .int
    · refine LinInv.of_agree hinv.lin (fun k hk => hag k fun hkO => ?_) (fun q hq => hag q fun hqO => ?_) (fun q hq v hv => rfl)
      · exact hnin k hkO (by simpa [St.ids] using hok.linOwned k hk)
      · have := hok.fzFresh q hq
        rw [hfr q hqO] at this
        cases this
  · have hpl : evalConstPath c.structs gl.ty gl.init (p ++ [σ'.word v']) = .oob := by
      rw [evalConstPath_append, hpath]
      simp [CPathRes.andThen, evalConstPath, hw]
    exact .inl ⟨.ub, Or.inl rfl, .ub (stepInst_constLoad_oob hxv hcd hgl' hpl)⟩

end sim

end Fe.Sonatina.Stage3.Place.ConstData
