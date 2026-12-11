import Fe.Sonatina.Stage3.Steps.CaeFlag
import Fe.Sonatina.Stage3.Steps.RangeClientV

/-!
# The `zext`, `clz` and `ctz` rules of the claims (`s4/passes`, T-CAE-2, T-CAE-3)

`v = zext x i256` of a value `x` declared `iM`, `M < 256`, is below `2 ^ M`: a run binds `x` to an integer of `M` bits (`EnvFits`),
and `zext` gives its value as an integer of 256 bits (`zextOfTy`, `zext_val`).  The range library's integer claims (`stepFacts`) and
claims about the words (`wstep`) give a `zext` no interval; this file adds the rule to both, as transfers of `Cfg/RangeHint.lean`:

* `zextT f`: the integer claims, `stepFacts` but for the rule (`zextT_sound`: a `TySound` transfer, since it reads the declared types
  of `f`);
* `wordZT f`: the claims about the words, `wstep` but for the rule, with `wentry` at the entry (`wzStep_wholds`, `wzStep_call`).  A
  comparison of a word nothing bounds with a `zext` result is recorded and refined by the word claims, so the edge of a branch on it
  bounds the word (`gt v1 (zext v17 i256)` false: `v1 < 2 ^ 64`).  The checker derives them (`zHint`: the empty hint where the derived
  one is not inductive) and carries them beside the plain word claims, which the guard reads (`Cfg/RangeGuard.lean`).

T-CAE-3 adds `clz` and `ctz` bound to an `i256` (`clzOf`): at most 256 (`clz_val`; H exits before Osaka, so a run that goes on has the
value), in both transfers.

`TySound T f I` is what the client of the flags needs of an integer transfer: `Transfer.IntSound` at environments that hold values of
their declared types.  `RBlkTW` and `holds_enter_tw` are `RangeClientV.RBlkW` and `holds_enter_w` for any transfer of word claims.
-/

namespace Fe.Sonatina.Stage3.Place.Cae

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.SccpAlias (tysOf)
open Fe.Sonatina.Stage3.Place.RangeClientV (enter_none)

/-! ## The transfer of the integer claims, with the declared types -/

/-- The transfer `T` keeps the integer claims along a run of `f` in `I`, at environments that hold values of their declared types:
    after a statement that gives values and after a call they hold of the environment that binds the results, and the entry block
    claims nothing.  `Transfer.IntSound` without the types is one (`ofInt`). -/
structure TySound (T : Transfer) (f : HFunc) (I : ExecutionEnv) : Prop where
  step : ∀ {c : H.Ctx} {F : RangeH.Facts} {e e' : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val},
    F.Holds e → EnvFits c.structs f e → Cfg.HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e' →
      (T.step F s).Holds e'
  call : ∀ {F : RangeH.Facts} {e e' : HEnv} {s : HStmt} {g : String} {as : List Operand} {vals : List H.Val}
      {structs : List (String × List Ty)},
    F.Holds e → s.inst = .base (.call g as) → H.bindVals structs e s.dsts vals = some e' → (T.step F s).Holds e'
  entry : T.entry f = []

theorem TySound.ofInt {T : Transfer} {f : HFunc} {I : ExecutionEnv} (h : T.IntSound I) : TySound T f I :=
  ⟨fun hF _ hs hbv => h.step hF hs hbv, h.call, h.entry f⟩

/-! ## The rule -/

/-- The declared types of `f` by id, in a map built once (`tysOf` by lookup, `tyMap_find`). -/
def tyMap (f : HFunc) : Steps.NatMap Ty := .ofList (Cfg.declsOf f)

theorem tyMap_find (f : HFunc) (x : Nat) : (tyMap f).find? x = tysOf f x := Steps.NatMap.find?_ofList _ _

/-- `v = zext x i256`, one result declared `i256`, of a variable `x` declared `iM` with `M < 256` (by the types `tys`): `(v, M)`. -/
def zextOfTy (tys : Steps.NatMap Ty) (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, ty)], .base (.cast .zext (.var x) tgt) =>
    match tys.find? x with
    | some (.int m) => if ty = .int 256 ∧ tgt = .int 256 ∧ m < 256 then some (v, m) else none
    | _ => none
  | _, _ => none

theorem zextOfTy_spec {tys : Steps.NatMap Ty} {s : HStmt} {v m : Nat} (h : zextOfTy tys s = some (v, m)) :
    ∃ x, s.dsts = [(v, .int 256)] ∧ s.inst = .base (.cast .zext (.var x) (.int 256)) ∧ tys.find? x = some (.int m) ∧
      m < 256 := by
  rcases s with ⟨ds, i⟩
  unfold zextOfTy at h
  simp only at h
  split at h
  · rename_i v' ty x tgt
    split at h
    · rename_i m' hty
      split at h
      · rename_i hc
        obtain ⟨rfl, rfl, hm⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨x, rfl, rfl, hty, hm⟩
      · cases h
    · cases h
  · cases h

theorem zextOfTy_call {tys : Steps.NatMap Ty} {s : HStmt} {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) : zextOfTy tys s = none := by
  rcases s with ⟨ds, i⟩
  simp only at hsi
  subst hsi
  unfold zextOfTy
  split
  · rename_i hsi
    cases hsi
  · rfl

/-- What the rule's statement gives, where the environment holds values of their declared types: an integer of 256 bits below
    `2 ^ M`, the state unchanged. -/
theorem zext_val {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    {v m : Nat} (hz : zextOfTy (tyMap f) s = some (v, m)) (hT : EnvFits c.structs f e)
    (hs : Cfg.HStep c I e st s (.ok vals st')) :
    ∃ n, vals = [.int 256 n] ∧ n < 2 ^ m ∧ m < 256 ∧ st' = st ∧ s.dsts = [(v, .int 256)] := by
  obtain ⟨x, hsd, hsi, hty, hm⟩ := zextOfTy_spec hz
  rw [tyMap_find] at hty
  have hi : H.stepInst c I e st s.inst = .ok vals st' := by
    cases hs with
    | ok hi => exact hi
    | alloca h' => rw [hsi] at h'; cases h'
    | objAlloc h' => rw [hsi] at h'; cases h'
    | malloc h' => rw [hsi] at h'; cases h'
  rw [hsi] at hi
  obtain ⟨X, V, hX, -, hcast, rfl, rfl⟩ := (FoldRules.stepInst_cast_ok (c := c) (I := I)).mp hi
  have hXe : e[x]? = some X := hX
  obtain ⟨n, rfl, hn⟩ := FoldRules.fit_int (hT x _ X (Steps.mem_of_lookup hty) hXe) (by omega)
  have hn256 : n < 2 ^ 256 := lt_trans hn (Nat.pow_lt_pow_right (by norm_num) hm)
  refine ⟨n, ?_, hn, hm, rfl, hsd⟩
  rw [castVal_zext hcast]
  show [H.Val.int 256 (wrap 256 (n : Int))] = [.int 256 n]
  rw [wrap_nat hn256]

/-! ## `clz` and `ctz` (T-CAE-3, class 5) -/

/-- `v = clz a` or `v = ctz a`, one result declared `i256`: `v`.  Its value is at most the width of `a`, 256 at that type (H exits
    before Osaka, so a run that goes on has the value). -/
def clzOf (s : HStmt) : Option Nat :=
  match s.dsts, s.inst with
  | [(v, ty)], .base (.clz _) | [(v, ty)], .base (.ctz _) => if ty = .int 256 then some v else none
  | _, _ => none

theorem clzOf_spec {s : HStmt} {v : Nat} (h : clzOf s = some v) :
    s.dsts = [(v, .int 256)] ∧ ∃ a, s.inst = .base (.clz a) ∨ s.inst = .base (.ctz a) := by
  rcases s with ⟨ds, i⟩
  unfold clzOf at h
  simp only at h
  split at h
  · rename_i v' ty a
    split at h
    · rename_i hty
      subst hty
      obtain rfl := Option.some.inj h
      exact ⟨rfl, a, .inl rfl⟩
    · cases h
  · rename_i v' ty a
    split at h
    · rename_i hty
      subst hty
      obtain rfl := Option.some.inj h
      exact ⟨rfl, a, .inr rfl⟩
    · cases h
  · cases h

theorem clzOf_call {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as)) : clzOf s = none := by
  rcases s with ⟨ds, i⟩
  simp only at hsi
  subst hsi
  unfold clzOf
  split
  · rename_i hsi
    cases hsi
  · rename_i hsi
    cases hsi
  · rfl

theorem ctz_le (bits w : Nat) : ((List.range bits).find? w.testBit).getD bits ≤ bits := by
  cases h : (List.range bits).find? w.testBit with
  | none => exact Nat.le_refl _
  | some i => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))

/-- What the rule's statement gives: an integer of 256 bits at most 256, the state unchanged. -/
theorem clz_val {c : H.Ctx} {I : ExecutionEnv} {e e' : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val} {v : Nat}
    (hz : clzOf s = some v) (hs : Cfg.HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e') :
    ∃ n, vals = [.int 256 n] ∧ n ≤ 256 ∧ st' = st ∧ s.dsts = [(v, .int 256)] := by
  obtain ⟨hsd, a, hsi⟩ := clzOf_spec hz
  have hi : H.stepInst c I e st s.inst = .ok vals st' := by
    rcases hsi with hsi | hsi <;> cases hs with
    | ok hi => exact hi
    | alloca h' => rw [hsi] at h'; cases h'
    | objAlloc h' => rw [hsi] at h'; cases h'
    | malloc h' => rw [hsi] at h'; cases h'
  have key : ∃ x : H.Val, ∃ r, r ≤ x.bits ∧ vals = [.int x.bits r] ∧ st' = st := by
    rcases hsi with hsi | hsi <;> rw [hsi] at hi <;> simp only [H.stepInst] at hi <;>
    · rcases hxa : H.evalOp e a with _ | x <;> rw [hxa] at hi
      · simp at hi
      rcases hxs : x.isScalar with _ | _
      · simp [hxs] at hi
      simp only [hxs, ite_true] at hi
      split at hi
      · simp only [H.IRes.ok.injEq] at hi
        refine ⟨x, _, ?_, hi.1.symm, hi.2.symm⟩
        first
          | (split <;> omega)
          | exact ctz_le _ _
      · cases hi
  obtain ⟨x, r, hr, rfl, rfl⟩ := key
  rw [hsd] at hbv
  obtain ⟨hb, -⟩ := bindVals_i256 hbv
  exact ⟨r, by rw [hb], by omega, rfl, hsd⟩

/-! ## The integer claims with the rule -/

/-- `stepFacts`, and the rule. -/
def zextStep (tys : Steps.NatMap Ty) (F : RangeH.Facts) (s : HStmt) : RangeH.Facts :=
  match zextOfTy tys s with
  | some (v, m) => (F.erase [v]).setIv (.var v) ⟨0, 2 ^ m - 1⟩
  | none =>
    match clzOf s with
    | some v => (F.erase [v]).setIv (.var v) ⟨0, 256⟩
    | none => stepFacts F s

/-- The integer claims of `f` with the rule; the entry block claims nothing. -/
def zextT (f : HFunc) : Transfer :=
  let tys := tyMap f
  ⟨zextStep tys, fun _ => []⟩

theorem zextT_sound {I : ExecutionEnv} (hcf : CalldataFits I) (f : HFunc) : TySound (zextT f) f I where
  step {c F e e' st st' s vals} hF hT hs hbv := by
    show (zextStep (tyMap f) F s).Holds e'
    unfold zextStep
    split
    · rename_i v m hz
      obtain ⟨n, rfl, hn, hm, -, hsd⟩ := zext_val hz hT hs
      rw [hsd] at hbv
      have he' := bindVals_single_env hbv
      refine Facts.holds_setIv (o := .var v) (Facts.holds_erase_insert hF he') fun w hw => ?_
      obtain rfl := Operand.var.inj hw
      exact ⟨n, by rw [he', insert_get, ite_eq_left rfl], lt_trans hn (Nat.pow_lt_pow_right (by norm_num) hm),
        ⟨Nat.zero_le _, Nat.le_sub_one_of_lt hn⟩⟩
    · split
      · rename_i v hz
        obtain ⟨n, rfl, hn, -, hsd⟩ := clz_val hz hs hbv
        rw [hsd] at hbv
        have he' := bindVals_single_env hbv
        refine Facts.holds_setIv (o := .var v) (Facts.holds_erase_insert hF he') fun w hw => ?_
        obtain rfl := Operand.var.inj hw
        exact ⟨n, by rw [he', insert_get, ite_eq_left rfl], by omega, ⟨Nat.zero_le _, hn⟩⟩
      · exact stepFacts_holds hcf hF hs hbv
  call {F e e' s g as vals structs} hF hsi hbv := by
    show (zextStep (tyMap f) F s).Holds e'
    unfold zextStep
    rw [zextOfTy_call hsi, clzOf_call hsi]
    exact (Transfer.int_sound hcf).call hF hsi hbv
  entry := rfl

/-! ## The claims about the words with the rule -/

/-- `wstep`, and the rule. -/
def wzStep (tys : Steps.NatMap Ty) (F : RangeH.Facts) (s : HStmt) : RangeH.Facts :=
  match zextOfTy tys s with
  | some (v, m) => (F.erase [v]).setIv (.var v) ⟨0, 2 ^ m - 1⟩
  | none =>
    match clzOf s with
    | some v => (F.erase [v]).setIv (.var v) ⟨0, 256⟩
    | none => wstep F s

/-- The claims about the words of `f` with the rule; the entry block claims the whole word of the 256-bit parameters (`wentry`). -/
def wordZT (f : HFunc) : Transfer :=
  let tys := tyMap f
  ⟨wzStep tys, wentry⟩

theorem wzStep_wholds {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {F : RangeH.Facts} {e e' : HEnv} {st st' : H.State}
    {s : HStmt} {vals : List H.Val} (hcf : CalldataFits I) (hV : EnvValid st.blocks.size e) (hF : F.WHolds st e)
    (hT : EnvFits c.structs f e) (hs : Cfg.HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e') : (wzStep (tyMap f) F s).WHolds st' e' := by
  unfold wzStep
  split
  · rename_i v m hz
    obtain ⟨n, rfl, hn, hm, rfl, hsd⟩ := zext_val hz hT hs
    rw [hsd] at hbv
    have he' := bindVals_single_env hbv
    refine Facts.wholds_setIv (o := .var v) (Facts.wholds_erase_insert hF he') fun w hw => ?_
    obtain rfl := Operand.var.inj hw
    exact ⟨_, by rw [he', insert_get, ite_eq_left rfl],
      wsat_int (lt_trans hn (Nat.pow_lt_pow_right (by norm_num) hm)) ⟨Nat.zero_le _, Nat.le_sub_one_of_lt hn⟩⟩
  · split
    · rename_i v hz
      obtain ⟨n, rfl, hn, rfl, hsd⟩ := clz_val hz hs hbv
      rw [hsd] at hbv
      have he' := bindVals_single_env hbv
      refine Facts.wholds_setIv (o := .var v) (Facts.wholds_erase_insert hF he') fun w hw => ?_
      obtain rfl := Operand.var.inj hw
      exact ⟨_, by rw [he', insert_get, ite_eq_left rfl], wsat_int (by omega) ⟨Nat.zero_le _, hn⟩⟩
    · exact wstep_wholds hcf hV hF hs hbv

theorem wzStep_call {structs : List (String × List Ty)} {f : HFunc} {F : RangeH.Facts} {e e' : HEnv} {st st' : H.State}
    {s : HStmt} {vals : List H.Val} {g : String} {as : List Operand} (hV : EnvValid st.blocks.size e) (hext : st.Ext st')
    (hF : F.WHolds st e) (hsi : s.inst = .base (.call g as)) (hbv : H.bindVals structs e s.dsts vals = some e') :
    (wzStep (tyMap f) F s).WHolds st' e' := by
  unfold wzStep
  rw [zextOfTy_call hsi, clzOf_call hsi]
  exact wstep_wholds_call hV hext hF hsi hbv

/-- On entering block `b` from `prev` in `env`, before its phis, at `st`: from no block, the claims of `b` about the words; from `p`,
    the claims about the words at the end of `p` by the transfer `T`, along the edge to `b`. -/
def RBlkTW (T : Transfer) (f : HFunc) (R : Hint) (env : HEnv) (st : H.State) (prev : Option Nat) (b : Nat) : Prop :=
  (prev = none → Facts.WHolds st env ⟨R.get b, []⟩) ∧
    ∀ p pb, prev = some p → f.block? p = some pb → (edgeFacts (exitFactsT T R pb) pb.term b).WHolds st env

/-- Entering a block: the claims about the words at its entry hold after its phis (the claims are inductive by `T`). -/
theorem holds_enter_tw {T : Transfer} {f : HFunc} {R : Hint} (hok : hintOkT T f R = true)
    {structs : List (String × List Ty)} {env env₁ : HEnv} {st : H.State} {prev : Option Nat} {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hi : BlockInv f structs env prev b) (hR : RBlkTW T f R env st prev b)
    (he : H.enter structs env prev blk = some env₁) : (factsTakeT T R blk 0).WHolds st env₁ := by
  have hid : blk.id = b := by simpa using List.find?_some hb
  have h0 : factsTakeT T R blk 0 = ⟨R.get b, []⟩ := by simp [factsTakeT, hid]
  rw [h0]
  cases prev with
  | none =>
    rw [enter_none he]
    exact hR.1 rfl
  | some p =>
    obtain ⟨hpr, hedge, -⟩ := hi.2.2
    obtain ⟨pb, hpb, hsucc⟩ := edge_skel.mp hedge
    have hblm : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
    have hpm : pb ∈ f.blocks := List.mem_of_find?_eq_some hpb
    have hpid : pb.id = p := by simpa using List.find?_some hpb
    have hpreds : pb ∈ predsOf f blk.id := by
      simp only [predsOf, List.mem_filter, hid]
      exact ⟨hpm, by simpa using hsucc⟩
    have hG := hR.2 p pb rfl hpb
    have hEF := enterFacts_wholds hG (hintOkT_nodup hok hblm) he
    have himp := hintOkT_pred hok hblm hpreds (by rw [hpid]; exact hpr)
    rw [hid, hpid] at himp
    exact Facts.wholds_mono hEF himp

/-- Where some claims of `f` are inductive, the empty hint is inductive by any transfer (the phis of each block are distinct). -/
theorem hintOkT_nil {T T' : Transfer} {f : HFunc} {R : Hint} (h : hintOkT T' f R = true) : hintOkT T f [] = true := by
  refine List.all_eq_true.mpr fun blk hb => ?_
  have := hintOkT_nodup h hb
  simp [Steps.NatMap.find?_ofList, Facts.impliesIv, this]

/-- Map-backed `zextStep` (`zextStepM_sound`). -/
def zextStepM (tys : Steps.NatMap Ty) (target : Option Nat) (M : FactsM) (s : HStmt) : FactsM :=
  match zextOfTy tys s with
  | some (v, m) => (M.erase [v]).setIv (.var v) ⟨0, 2 ^ m - 1⟩
  | none =>
    match clzOf s with
    | some v => (M.erase [v]).setIv (.var v) ⟨0, 256⟩
    | none => stepFactsM target M s

theorem zextStepM_sound (tys : Steps.NatMap Ty) : StepM.Sound (zextStepM tys) ⟨zextStep tys, fun _ => []⟩ := by
  intro target M F s h
  change (zextStepM tys target M s).Equiv target (zextStep tys F s)
  unfold zextStepM zextStep
  cases zextOfTy tys s with
  | some p => exact (h.erase_equiv _).setIv_equiv _ _
  | none =>
    cases clzOf s with
    | some v => exact (h.erase_equiv _).setIv_equiv _ _
    | none => exact stepFactsM_equiv h s

/-- Map-backed `wzStep` (`wzStepM_sound`). -/
def wzStepM (tys : Steps.NatMap Ty) (target : Option Nat) (M : FactsM) (s : HStmt) : FactsM :=
  match zextOfTy tys s with
  | some (v, m) => (M.erase [v]).setIv (.var v) ⟨0, 2 ^ m - 1⟩
  | none =>
    match clzOf s with
    | some v => (M.erase [v]).setIv (.var v) ⟨0, 256⟩
    | none => wstepM target M s

theorem wzStepM_sound (tys : Steps.NatMap Ty) : StepM.Sound (wzStepM tys) ⟨wzStep tys, wentry⟩ := by
  intro target M F s h
  change (wzStepM tys target M s).Equiv target (wzStep tys F s)
  unfold wzStepM wzStep
  cases zextOfTy tys s with
  | some p => exact (h.erase_equiv _).setIv_equiv _ _
  | none =>
    cases clzOf s with
    | some v => exact (h.erase_equiv _).setIv_equiv _ _
    | none => exact wstepM_sound target M F s h

/-- The claims about the words with the rule, reusing precomputed `tys` and `pre` (`zHintWith_ok`). -/
def zHintWith (f : HFunc) (tys : Steps.NatMap Ty) (pre : HintPre) : Hint :=
  let TZ : Transfer := ⟨wzStep tys, wentry⟩
  let sm := wzStepM tys
  let RZ := deriveHintTM sm TZ f pre []
  if hintOkWithM sm TZ f pre.reach pre.preds RZ then RZ else []

theorem zHintWith_ok {T : Transfer} {f : HFunc} {pre : HintPre} {R : Hint} (hP : Cfg.hPre f = true)
    (hr : pre.reach = f.dom.reach) (hp : pre.preds = predMap f) (h : hintOkT T f R = true) :
    hintOkT (wordZT f) f (zHintWith f (tyMap f) pre) = true := by
  unfold zHintWith
  dsimp only
  split
  · rename_i hc
    rw [hr, hp] at hc
    exact hintOkT_of_hintOkWithM_hPre (wzStepM_sound (tyMap f)) hP hc
  · exact hintOkT_nil h

/-- The claims about the words with the rule, derived (`deriveHintT`) and kept if inductive, else none. -/
def zHint (f : HFunc) (pre : HintPre) : Hint :=
  let TZ := wordZT f
  let RZ := deriveHintT TZ f pre []
  if hintOkT TZ f RZ then RZ else []

theorem zHint_ok {T : Transfer} {f : HFunc} {pre : HintPre} {R : Hint} (h : hintOkT T f R = true) :
    hintOkT (wordZT f) f (zHint f pre) = true := by
  unfold zHint
  dsimp only
  split
  · assumption
  · exact hintOkT_nil h

end Fe.Sonatina.Stage3.Place.Cae
