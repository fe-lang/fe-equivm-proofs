import Fe.Sonatina.Stage3.Steps.CaeFlag
import Fe.Sonatina.Stage3.Steps.RangeClientV

/-!
# The `zext` rule of the claims (`s4/passes`, T-CAE-2)

`v = zext x i256` of a value `x` declared `iM`, `M < 256`, is below `2 ^ M`: a run binds `x` to an integer of `M` bits (`EnvFits`),
and `zext` gives its value as an integer of 256 bits (`zextOfTy`, `zext_val`).  The range library's integer claims (`stepFacts`) and
claims about the words (`wstep`) give a `zext` no interval; this file adds the rule to both, as transfers of `Cfg/RangeHint.lean`:

* `zextT f`: the integer claims, `stepFacts` but for the rule (`zextT_sound`: a `TySound` transfer, since it reads the declared types
  of `f`);
* `wordZT f`: the claims about the words, `wstep` but for the rule, with `wentry` at the entry (`wzStep_wholds`, `wzStep_call`).  A
  comparison of a word nothing bounds with a `zext` result is recorded and refined by the word claims, so the edge of a branch on it
  bounds the word (`gt v1 (zext v17 i256)` false: `v1 < 2 ^ 64`).  The checker derives them (`zHint`: the empty hint where the derived
  one is not inductive) and carries them beside the plain word claims, which the guard reads (`Cfg/RangeGuard.lean`).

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

/-- `v = zext x i256`, one result declared `i256`, of a variable `x` declared `iM` with `M < 256`: `(v, M)`. -/
def zextOfTy (f : HFunc) (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, ty)], .base (.cast .zext (.var x) tgt) =>
    match tysOf f x with
    | some (.int m) => if ty = .int 256 ∧ tgt = .int 256 ∧ m < 256 then some (v, m) else none
    | _ => none
  | _, _ => none

theorem zextOfTy_spec {f : HFunc} {s : HStmt} {v m : Nat} (h : zextOfTy f s = some (v, m)) :
    ∃ x, s.dsts = [(v, .int 256)] ∧ s.inst = .base (.cast .zext (.var x) (.int 256)) ∧ tysOf f x = some (.int m) ∧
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

theorem zextOfTy_call {f : HFunc} {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as)) :
    zextOfTy f s = none := by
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
    {v m : Nat} (hz : zextOfTy f s = some (v, m)) (hT : EnvFits c.structs f e) (hs : Cfg.HStep c I e st s (.ok vals st')) :
    ∃ n, vals = [.int 256 n] ∧ n < 2 ^ m ∧ m < 256 ∧ st' = st ∧ s.dsts = [(v, .int 256)] := by
  obtain ⟨x, hsd, hsi, hty, hm⟩ := zextOfTy_spec hz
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

/-! ## The integer claims with the rule -/

/-- `stepFacts`, and the rule. -/
def zextStep (f : HFunc) (F : RangeH.Facts) (s : HStmt) : RangeH.Facts :=
  match zextOfTy f s with
  | some (v, m) => (F.erase [v]).setIv (.var v) ⟨0, 2 ^ m - 1⟩
  | none => stepFacts F s

/-- The integer claims of `f` with the rule; the entry block claims nothing. -/
def zextT (f : HFunc) : Transfer := ⟨zextStep f, fun _ => []⟩

theorem zextT_sound {I : ExecutionEnv} (hcf : CalldataFits I) (f : HFunc) : TySound (zextT f) f I where
  step {c F e e' st st' s vals} hF hT hs hbv := by
    show (zextStep f F s).Holds e'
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
    · exact stepFacts_holds hcf hF hs hbv
  call {F e e' s g as vals structs} hF hsi hbv := by
    show (zextStep f F s).Holds e'
    unfold zextStep
    rw [zextOfTy_call hsi]
    exact (Transfer.int_sound hcf).call hF hsi hbv
  entry := rfl

/-! ## The claims about the words with the rule -/

/-- `wstep`, and the rule. -/
def wzStep (f : HFunc) (F : RangeH.Facts) (s : HStmt) : RangeH.Facts :=
  match zextOfTy f s with
  | some (v, m) => (F.erase [v]).setIv (.var v) ⟨0, 2 ^ m - 1⟩
  | none => wstep F s

/-- The claims about the words of `f` with the rule; the entry block claims the whole word of the 256-bit parameters (`wentry`). -/
def wordZT (f : HFunc) : Transfer := ⟨wzStep f, wentry⟩

theorem wzStep_wholds {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {F : RangeH.Facts} {e e' : HEnv} {st st' : H.State}
    {s : HStmt} {vals : List H.Val} (hcf : CalldataFits I) (hV : EnvValid st.blocks.size e) (hF : F.WHolds st e)
    (hT : EnvFits c.structs f e) (hs : Cfg.HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e') : (wzStep f F s).WHolds st' e' := by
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
  · exact wstep_wholds hcf hV hF hs hbv

theorem wzStep_call {structs : List (String × List Ty)} {f : HFunc} {F : RangeH.Facts} {e e' : HEnv} {st st' : H.State}
    {s : HStmt} {vals : List H.Val} {g : String} {as : List Operand} (hV : EnvValid st.blocks.size e) (hext : st.Ext st')
    (hF : F.WHolds st e) (hsi : s.inst = .base (.call g as)) (hbv : H.bindVals structs e s.dsts vals = some e') :
    (wzStep f F s).WHolds st' e' := by
  unfold wzStep
  rw [zextOfTy_call hsi]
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

/-- The claims about the words with the rule, derived (`deriveHintT`) and kept if inductive, else none. -/
def zHint (f : HFunc) (pre : HintPre) : Hint :=
  let RZ := deriveHintT (wordZT f) f pre []
  if hintOkT (wordZT f) f RZ then RZ else []

theorem zHint_ok {T : Transfer} {f : HFunc} {pre : HintPre} {R : Hint} (h : hintOkT T f R = true) :
    hintOkT (wordZT f) f (zHint f pre) = true := by
  unfold zHint
  dsimp only
  split
  · assumption
  · exact hintOkT_nil h

end Fe.Sonatina.Stage3.Place.Cae
