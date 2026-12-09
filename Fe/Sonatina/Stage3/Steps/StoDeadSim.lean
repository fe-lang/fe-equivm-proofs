import Fe.Sonatina.Stage3.Steps.StoWorld
import Fe.Sonatina.Stage3.Steps.LsCoverSim
import Fe.Sonatina.Stage3.Steps.LsFacts

/-!
# Overwritten storage stores: the proof (`load_store`, E2)

`deadSim`: an output `StoDead.deadOk` accepts refines its input, at `Rel.eqSub`, for any calls.  The output's run comes from
`FuncSim.refl`, and the input runs each of its blocks (`body_dead`) with the same statements but for the removed stores.

Outside a static call a removed store writes the code owner's storage, so from it to the kept store that overwrites it the
states differ only in the owner's storage words at the pending slots (`Win`, `StoWorld.AccAg`).  A statement there
(`StoDead.step`) is a store, which writes both alike (`AccAg.store_both`); a load of the other kind or of a slot provably another,
which reads the same word (`AccAg.load`); or an instruction that neither reads nor writes the world nor adds a block
(`StoDead.memInst`): it runs on the input's state as on the output's (`StoWorld.hstep_ww`), and keeps the address words, so the
pending slots' words stay where they were; or an allocation while every pending slot is an immediate: it runs alike
(`StoWorld.hstep_alloc_ww`), and an immediate's word is its number, whatever the blocks.  When none is pending the states are equal (`Win.nil`).

Under a static call the input exits `static` at the removed store.  No kept store has run in the block (it would have exited
`static` first), so the statements after it, up to a kept store, are loads and pure instructions, which do not halt; the output
exits `static` at that store (`static_tail`), and the block's end comes after it.
-/

namespace Fe.Sonatina.Stage3.Place.StoDead

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.StoFwd (loadOf storeOf slotNe wordOp)
open Fe.Sonatina.Stage3.Place.StoWorld
open Fe.Sonatina.Stage3.Place.LsFacts (domAt_le ops_dom evalOp_frame)

/-! ## The invariant of a window -/

/-- The words of the pending slots: kind `t` at the word in `σ` of the value of a pending slot operand of kind `t`. -/
def PendW (P : List (Bool × Operand)) (env : HEnv) (σ : H.State) (t : Bool) (k : UInt256) : Prop :=
  ∃ a, (t, a) ∈ P ∧ ∃ x, H.evalOp env a = some x ∧ σ.uword x = k

/-- At the point before statement `k` of block `b`, with the pending slots `P` and `pk`: a kept store has run, or a slot is
    pending, only outside a static call; the pending slot operands are in scope; and the input's state `σs` is the output's `σo`
    with an account map that differs from it only in the code owner's storage words at the pending slots. -/
def Win (f : HFunc) (I : ExecutionEnv) (b k : Nat) (pk : Bool) (P : List (Bool × Operand)) (env : HEnv)
    (σs σo : H.State) : Prop :=
  (pk = true → I.perm = true) ∧ (P ≠ [] → I.perm = true) ∧ (∀ p ∈ P, ∀ x, p.2 = .var x → DomAt f.skel f.dom b k x) ∧
    ∃ acc, σs = { σo with world := { σo.world with accounts := acc } } ∧ AccAg I (PendW P env σo) acc σo.world.accounts

theorem Win.nil {f : HFunc} {I : ExecutionEnv} {b k : Nat} {pk : Bool} {env : HEnv} {σs σo : H.State}
    (h : Win f I b k pk [] env σs σo) : σs = σo := by
  obtain ⟨-, -, -, acc, rfl, hA⟩ := h
  have hA' : AccAg I (fun _ _ => False) acc σo.world.accounts := hA.mono fun _ _ ⟨_, ha, _⟩ => by cases ha
  rw [hA'.eq]

theorem Win.refl {f : HFunc} {I : ExecutionEnv} {b k : Nat} {pk : Bool} {env : HEnv} (σ : H.State)
    (hpk : pk = true → I.perm = true) : Win f I b k pk [] env σ σ :=
  ⟨hpk, fun h => absurd rfl h, (fun _ hp => by cases hp), σ.world.accounts, rfl,
    (AccAg.refl I _).mono fun _ _ h => h.elim⟩

theorem mem_addP {P : List (Bool × Operand)} {ta p : Bool × Operand} :
    p ∈ (if P.contains ta then P else ta :: P) ↔ p = ta ∨ p ∈ P := by
  split
  · rename_i h
    refine ⟨.inr, fun hp => ?_⟩
    rcases hp with rfl | hp
    · simpa using h
    · exact hp
  · simp

/-! ## The statements -/

theorem dropOf_spec {decls : List (Nat × Ty)} {s : HStmt} {t : Bool} {a : Operand} (h : dropOf decls s = some (t, a)) :
    ∃ v, s.dsts = [] ∧ storeOf s.inst = some (t, a, v) ∧ wordOp decls a = true ∧ AdceH.valOp decls v = true := by
  unfold dropOf at h
  split at h
  · rename_i t' a' v hds hst
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true] at hc
      exact ⟨v, hds, hst, hc.1, hc.2⟩
    · cases h
  · cases h

theorem wordOp_valOp {decls : List (Nat × Ty)} {a : Operand} (h : wordOp decls a = true) : AdceH.valOp decls a = true := by
  cases a with
  | var x =>
    simp only [wordOp, beq_iff_eq] at h
    simp [AdceH.valOp, AdceH.opTy, AdceH.immOk, h, Ty.value, widths]
  | imm w n =>
    simp only [wordOp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [AdceH.valOp, AdceH.opTy, AdceH.immOk, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by decide, h⟩

theorem step_cases {pk : Bool} {P P' : List (Bool × Operand)} {s : HStmt} (h : step pk P s = some P') :
    (∃ t a v, storeOf s.inst = some (t, a, v) ∧ P' = P.filter fun p => !(p.1 == t && p.2 == a)) ∨
    (storeOf s.inst = none ∧ ∃ t a, loadOf s.inst = some (t, a) ∧ (∀ p ∈ P, p.1 = t → slotNe p.2 a = true) ∧ P' = P) ∨
    (storeOf s.inst = none ∧ loadOf s.inst = none ∧
      (P = [] ∨ pureInst s.inst = true ∨
        (pk = true ∧ (memInst s.inst = true ∨ allocInst s.inst = true ∧ ∀ p ∈ P, ∃ w n, p.2 = .imm w n))) ∧
      P' = P) := by
  unfold step at h
  split at h
  · next t a v hsto => exact .inl ⟨t, a, v, hsto, (Option.some.inj h).symm⟩
  · next hsto =>
    split at h
    · next t a hlo =>
      split at h
      · next hall =>
        refine .inr (.inl ⟨hsto, t, a, hlo, fun p hp hpt => ?_, (Option.some.inj h).symm⟩)
        have := List.all_eq_true.mp hall p hp
        simpa [hpt] using this
      · cases h
    · next hlo =>
      split at h
      · next hc =>
        refine .inr (.inr ⟨hsto, hlo, ?_, (Option.some.inj h).symm⟩)
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hc
        rcases hc with (h0 | h0) | ⟨h0, h1 | ⟨h1, h2⟩⟩
        · exact .inl h0
        · exact .inr (.inl h0)
        · exact .inr (.inr ⟨h0, .inl h1⟩)
        · refine .inr (.inr ⟨h0, .inr ⟨h1, fun ⟨t, a⟩ hp => ?_⟩⟩)
          have := h2 _ hp
          cases a with
          | imm w n => exact ⟨w, n, rfl⟩
          | var x => simp at this
      · cases h

section body

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

/-- A store's operands, where `PointInv` holds and both are of value types, evaluate to scalars. -/
theorem store_args {f : HFunc} (hP : hPre f = true) {b k : Nat} {bb : HBlock} (hbb : f.block? b = some bb)
    (hr : (f.dom.reach.find? b).isSome = true) {s : HStmt} (hs : bb.body[k]? = some s) {env : HEnv}
    (hpi : PointInv f c.structs b k env) {t : Bool} {a v : Operand} (hi : s.inst = .base (.evm (storeOp t) [a, v]))
    (ha : AdceH.valOp f.decls a = true) (hv : AdceH.valOp f.decls v = true) :
    ∃ x y, [a, v].mapM (H.evalOp env) = some [x, y] ∧ H.evalOp env a = some x ∧ x.isScalar = true ∧
      y.isScalar = true := by
  have hok := stmt_uses hP hbb hr hs hpi
  rw [hi] at hok
  obtain ⟨vs, hvs, hsc, -⟩ := AdceH.mapM_valOp (f := f) (structs := c.structs) (env := env) (args := [a, v])
    (by simp [ha, hv]) (fun o ho => hok o (by simpa [HInst.args, HInst.skel, Inst.args] using ho))
  obtain ⟨x, y, hx, -, rfl⟩ := mapM_two hvs
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hsc
  exact ⟨x, y, hvs, hx, hsc.1, hsc.2⟩

/-- Under a static call, from a removed store on: the output halts `static` at its next kept store. -/
theorem static_tail (hperm : I.perm = false) {decls : List (Nat × Ty)} :
    ∀ (inp : List HStmt) (P : List (Bool × Operand)) (out : List HStmt), go decls false P inp out = true → P ≠ [] →
    ∀ {env : (HLang c I).Env} {σ : (HLang c I).St} {bo : (HLang c I).BO}, ExecBodyO (HLang c I) C env out σ bo →
    bo = .halt (.ends (.error .static))
  | [], P, out, hg, hP, env, σ, bo, h => by
    simp only [go, Bool.and_eq_true, List.isEmpty_iff] at hg
    exact absurd hg.1 hP
  | s :: ss, P, out, hg, hP, env, σ, bo, h => by
    simp only [go] at hg
    split at hg
    · refine static_tail hperm ss _ out hg ?_ h
      split
      · split <;> simp_all
      · exact hP
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨hhd, hg⟩ := hg
      obtain ⟨ts, rfl⟩ : ∃ ts, out = s :: ts := by
        cases out with
        | nil => simp at hhd
        | cons t ts =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          exact ⟨ts, by rw [hhd]⟩
      simp only [List.tail_cons] at hg
      have hnc : ∀ {g as}, hSyn.call? s = some (g, as) → (storeOf s.inst).isSome ∨ (loadOf s.inst).isSome ∨
          pureInst s.inst = true → False := fun hcs hk => by
        rw [hSyn_call.mp hcs] at hk
        simp [storeOf, loadOf, pureInst] at hk
      cases hst : step false P s with
      | none => rw [hst] at hg; cases hg
      | some P' =>
        rw [hst] at hg
        dsimp only at hg
        rcases step_cases hst with ⟨t, a, v, hsto, -⟩ | ⟨hsto, t, a, hlo, -, hPP⟩ | ⟨hsto, hlo, hc, hPP⟩
        · have hi := storeOf_some hsto
          cases h with
          | step h' =>
            obtain ⟨_, _, _, _, _, _, hR⟩ := hstep_store hi h'
            simp only [hperm, Bool.false_eq_true, ite_false] at hR
            cases hR
          | halt h' =>
            obtain ⟨_, _, _, _, _, _, hR⟩ := hstep_store hi h'
            simp only [hperm, Bool.false_eq_true, ite_false] at hR
            cases hR
            rfl
          | call hcs => exact (hnc hcs (.inl (by simp [hsto]))).elim
          | callHalt hcs => exact (hnc hcs (.inl (by simp [hsto]))).elim
        · subst P'
          have hi := loadOf_some hlo
          simp only [hsto, Option.isSome_none, Bool.or_false] at hg
          cases h with
          | step h' _ hrest => exact static_tail hperm ss P ts hg hP hrest
          | halt h' =>
            obtain ⟨_, _, _, hR⟩ := hstep_load hi h'
            cases hR
          | call hcs => exact (hnc hcs (.inr (.inl (by simp [hlo])))).elim
          | callHalt hcs => exact (hnc hcs (.inr (.inl (by simp [hlo])))).elim
        · subst P'
          have hpure : pureInst s.inst = true := by
            rcases hc with h0 | h0 | ⟨h0, -⟩
            · exact absurd h0 hP
            · exact h0
            · cases h0
          simp only [hsto, Option.isSome_none, Bool.or_false] at hg
          cases h with
          | step h' _ hrest => exact static_tail hperm ss P ts hg hP hrest
          | halt h' =>
            obtain ⟨hna, hno, hnm⟩ := memInst_steps (pure_mem hpure)
            have hnh := stepInst_pure c I env σ hpure
            rcases hstep_of_inst h' hna hno hnm with ⟨_, _, he, -⟩ | ⟨_, -, hex⟩ | ⟨-, hub⟩
            · cases he
            · rw [hex] at hnh; exact hnh.elim
            · rw [hub] at hnh; exact hnh.elim
          | call hcs => exact (hnc hcs (.inr (.inr hpure))).elim
          | callHalt hcs => exact (hnc hcs (.inr (.inr hpure))).elim

/-- The input runs the statements `inp` of its block from the place `k` as the output runs `out`. -/
theorem body_dead {f : HFunc} (hP : hPre f = true) {b : Nat} {bb : HBlock} (hbb : f.block? b = some bb)
    (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (inp : List HStmt) (pk : Bool) (P : List (Bool × Operand)) (out : List HStmt), go f.decls pk P inp out = true →
    ∀ {k : Nat}, bb.body.drop k = inp → ∀ {env : (HLang c I).Env} {σs σo : (HLang c I).St} {bo : (HLang c I).BO},
    PointInv f c.structs b k env → Win f I b k pk P env σs σo → ExecBodyO (HLang c I) C env out σo bo →
    ExecBodyO (HLang c I) C env inp σs bo
  | [], pk, P, out, hg, k, hk, env, σs, σo, bo, hpi, hW, h => by
    simp only [go, Bool.and_eq_true, List.isEmpty_iff] at hg
    obtain ⟨rfl, rfl⟩ := hg
    rw [hW.nil]
    cases h
    exact .nil
  | s :: ss, pk, P, out, hg, k, hk, env, σs, σo, bo, hpi, hW, h => by
    have hs : bb.body[k]? = some s := by
      have := congrArg (·[0]?) hk
      simpa [List.getElem?_drop] using this
    have hk' : bb.body.drop (k + 1) = ss := by
      have := congrArg (List.drop 1) hk
      rw [List.drop_drop] at this
      simpa [Nat.add_comm] using this
    have hops := ops_dom hP hbb hr hs
    have hW0 := hW
    obtain ⟨hpk, hpe, hsc, acc, rfl, hA⟩ := hW
    simp only [go] at hg
    split at hg
    · -- a removed store
      rename_i hdrop
      simp only [Bool.and_eq_true] at hdrop
      obtain ⟨⟨t, a⟩, hta⟩ := Option.isSome_iff_exists.mp hdrop.1
      obtain ⟨v, hds, hsto, hwa, hvv⟩ := dropOf_spec hta
      have hi := storeOf_some hsto
      obtain ⟨x, y, hxy, hxa, hx, hy⟩ := store_args hP hbb hr hs hpi hi (wordOp_valOp hwa) hvv
      have hbv : H.bindVals c.structs env s.dsts [] = some env := by simp [hds, H.bindVals]
      rw [hta] at hg
      dsimp only at hg
      have hadom : ∀ z, a = .var z → DomAt f.skel f.dom b k z :=
        fun z hz => hops a (by rw [hi]; simp [HInst.ops, Inst.args]) z hz
      cases hperm : I.perm
      · -- under a static call the input exits here, and the output at its next kept store
        have hP0 : P = [] := by
          by_contra hne
          rw [hpe hne] at hperm
          cases hperm
        have hpk0 : pk = false := by
          cases pk with
          | false => rfl
          | true => rw [hpk rfl] at hperm; cases hperm
        subst hP0 hpk0
        have hbo := static_tail hperm ss _ out hg (by simp) h
        subst hbo
        refine .halt (.exit ?_)
        rw [hi, stepInst_store hxy hx hy, hperm]
        rfl
      · have hW' : Win f I b (k + 1) pk (if P.contains (t, a) then P else (t, a) :: P) env
            { σo with world := { σo.world with accounts := sStore t I acc (σo.uword x) (σo.uword y) } } σo := by
          refine ⟨hpk, fun _ => hperm, fun p hp z hz => ?_, _, rfl, ?_⟩
          · rcases mem_addP.mp hp with rfl | hp
            · exact domAt_le (hadom z hz)
            · exact domAt_le (hsc p hp z hz)
          · refine (hA.store_left t (σo.uword x) (σo.uword y)).mono fun t' k' hp => ?_
            rcases hp with ⟨a', ha', x', hx', hk⟩ | ⟨rfl, rfl⟩
            · exact ⟨a', mem_addP.mpr (.inr ha'), x', hx', hk⟩
            · exact ⟨a, mem_addP.mpr (.inl rfl), x, hxa, rfl⟩
        have h1 : H.stepInst c I env { σo with world := { σo.world with accounts := acc } } s.inst =
            .ok [] { σo with world := { σo.world with accounts := sStore t I acc (σo.uword x) (σo.uword y) } } := by
          rw [hi, stepInst_store hxy hx hy, hperm]
          rfl
        exact .step (.ok h1) hbv (body_dead hP hbb hr ss pk _ out hg hk' (point_succ hP hbb hs hpi hbv) hW' h)
    · -- a statement both run
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨hhd, hg⟩ := hg
      obtain ⟨ts, rfl⟩ : ∃ ts, out = s :: ts := by
        cases out with
        | nil => simp at hhd
        | cons t ts =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          exact ⟨ts, by rw [hhd]⟩
      simp only [List.tail_cons] at hg
      cases hst : step pk P s with
      | none => rw [hst] at hg; cases hg
      | some P' =>
        rw [hst] at hg
        dsimp only at hg
        rcases step_cases hst with ⟨t, a, v, hsto, rfl⟩ | ⟨hsto, t, a, hlo, hall, hPP⟩ | ⟨hsto, hlo, hc, hPP⟩
        · -- a kept store
          have hi := storeOf_some hsto
          simp only [hsto, Option.isSome_some, Bool.or_true] at hg
          have hnc : ∀ {g as}, hSyn.call? s = some (g, as) → False := fun hcs => by
            rw [hSyn_call.mp hcs] at hi
            cases hi
          cases h with
          | @step _ env' _ _ _ σo' vals _ h' hbv hrest =>
            obtain ⟨x, y, hx, hy, hxs, hys, hR⟩ := hstep_store hi h'
            cases hperm : I.perm
            · simp only [hperm, Bool.false_eq_true, ite_false] at hR
              cases hR
            · simp only [hperm, ite_true] at hR
              cases hR
              obtain rfl := (bindVals_nil hbv).symm
              have hxy : [a, v].mapM (H.evalOp env) = some [x, y] := by simp [hx, hy]
              have h1 : H.stepInst c I env { σo with world := { σo.world with accounts := acc } } s.inst =
                  .ok [] { σo with world := { σo.world with accounts := sStore t I acc (σo.uword x) (σo.uword y) } } := by
                rw [hi, stepInst_store hxy hxs hys, hperm]
                rfl
              have hW' : Win f I b (k + 1) true (P.filter fun p => !(p.1 == t && p.2 == a)) env
                  { σo with world := { σo.world with accounts := sStore t I acc (σo.uword x) (σo.uword y) } }
                  { σo with world := { σo.world with accounts := (sStore t I σo.world.accounts (σo.uword x) (σo.uword y)) } } := by
                refine ⟨fun _ => hperm, fun _ => hperm, fun p hp z hz => domAt_le (hsc p (List.mem_filter.mp hp).1 z hz),
                  _, rfl, ?_⟩
                refine (hA.store_both t (σo.uword x) (σo.uword y)).mono fun t' k' ⟨⟨a', ha', x', hx', hk⟩, hne⟩ => ?_
                refine ⟨a', List.mem_filter.mpr ⟨ha', ?_⟩, x', hx', hk⟩
                have hn : ¬(t' = t ∧ a' = a) := fun ⟨h1, h2⟩ => by
                  subst h2
                  rw [hx] at hx'
                  cases hx'
                  exact hne ⟨h1, hk.symm⟩
                by_cases h1 : t' = t
                · have h2 : a' ≠ a := fun h2 => hn ⟨h1, h2⟩
                  simp [h1, h2]
                · simp [h1]
              exact .step (.ok h1) hbv (body_dead hP hbb hr ss _ _ ts hg hk' (point_succ hP hbb hs hpi hbv) hW' hrest)
          | halt h' =>
            obtain ⟨x, y, hx, hy, hxs, hys, hR⟩ := hstep_store hi h'
            cases hperm : I.perm
            · have hP0 : P = [] := by
                by_contra hne
                rw [hpe hne] at hperm
                cases hperm
              subst hP0
              rw [hW0.nil]
              exact .halt h'
            · simp only [hperm, ite_true] at hR
              cases hR
          | call hcs => exact (hnc hcs).elim
          | callHalt hcs => exact (hnc hcs).elim
        · -- a kept load
          subst P'
          have hi := loadOf_some hlo
          simp only [hsto, Option.isSome_none, Bool.or_false] at hg
          have hnc : ∀ {g as}, hSyn.call? s = some (g, as) → False := fun hcs => by
            rw [hSyn_call.mp hcs] at hi
            cases hi
          cases h with
          | @step _ env' _ _ _ σo' vals _ h' hbv hrest =>
            obtain ⟨x, hx, hxs, hR⟩ := hstep_load hi h'
            cases hR
            have hnp : ¬ PendW P env σo t (σo.uword x) := fun ⟨a', ha', x', hx', hk⟩ =>
              slotNe_word (hall (t, a') ha' rfl) hx' hx σo hk
            have h1 : H.stepInst c I env { σo with world := { σo.world with accounts := acc } } s.inst =
                .ok [.int 256 (sWord t I σo.world.accounts (σo.uword x)).toNat]
                  { σo with world := { σo.world with accounts := acc } } := by
              rw [hi, stepInst_load hx hxs, ← hA.load hnp]
              rfl
            have hW' : Win f I b (k + 1) pk P env' { σo with world := { σo.world with accounts := acc } } σo :=
              ⟨hpk, hpe, fun p hp z hz => domAt_le (hsc p hp z hz), acc, rfl, hA.mono fun t' k' ⟨a', ha', x', hx', hk⟩ =>
                ⟨a', ha', x', (by rw [evalOp_frame hP hbb hs hbv (hsc (t', a') ha')]; exact hx'), hk⟩⟩
            exact .step (.ok h1) hbv (body_dead hP hbb hr ss _ _ ts hg hk' (point_succ hP hbb hs hpi hbv) hW' hrest)
          | halt h' =>
            obtain ⟨_, _, _, hR⟩ := hstep_load hi h'
            cases hR
          | call hcs => exact (hnc hcs).elim
          | callHalt hcs => exact (hnc hcs).elim
        · -- anything else
          subst P'
          simp only [hsto, Option.isSome_none, Bool.or_false] at hg
          by_cases hPe : P = []
          · subst hPe
            rw [hW0.nil]
            cases h with
            | step h' hbv hrest =>
              exact .step h' hbv (body_dead hP hbb hr ss _ _ ts hg hk' (point_succ hP hbb hs hpi hbv)
                (Win.refl _ hpk) hrest)
            | halt h' => exact .halt h'
            | call hcs ha hc hbv hrest =>
              exact .call hcs ha hc hbv (body_dead hP hbb hr ss _ _ ts hg hk' (point_succ hP hbb hs hpi hbv)
                (Win.refl _ hpk) hrest)
            | callHalt hcs ha hc => exact .callHalt hcs ha hc
          · have hmem : memInst s.inst = true ∨ allocInst s.inst = true ∧ ∀ p ∈ P, ∃ w n, p.2 = .imm w n := by
              rcases hc with h0 | h0 | ⟨-, h0⟩
              · exact absurd h0 hPe
              · exact .inl (pure_mem h0)
              · exact h0
            have hnc : ∀ {g as}, hSyn.call? s = some (g, as) → False := fun hcs => by
              rw [hSyn_call.mp hcs] at hmem
              simp [memInst, pureInst, allocInst] at hmem
            rcases hmem with hmem | ⟨hal, himm⟩
            swap
            · -- an allocation: the pending slots are immediates, whose words no block changes
              cases h with
              | @step _ env' _ _ _ σo' vals _ h' hbv hrest =>
                have h1 := hstep_alloc_ww hal h' { σo.world with accounts := acc }
                have hwo := hstep_alloc_world hal h'
                have hW' : Win f I b (k + 1) pk P env' { σo' with world := { σo.world with accounts := acc } } σo' := by
                  refine ⟨hpk, hpe, fun p hp z hz => domAt_le (hsc p hp z hz), acc, by rw [hwo], ?_⟩
                  rw [hwo]
                  exact hA.mono fun t' k' ⟨a', ha', x', hx', hk⟩ => by
                    obtain ⟨w, n, hw⟩ := himm (t', a') ha'
                    simp only at hw
                    subst hw
                    simp only [H.evalOp, Option.some.injEq] at hx'
                    subst hx'
                    exact ⟨_, ha', _, rfl, hk⟩
                exact .step h1 hbv (body_dead hP hbb hr ss _ _ ts hg hk' (point_succ hP hbb hs hpi hbv) hW' hrest)
              | halt h' => exact .halt (hstep_alloc_ww hal h' { σo.world with accounts := acc })
              | call hcs => exact (hnc hcs).elim
              | callHalt hcs => exact (hnc hcs).elim
            cases h with
            | @step _ env' _ _ _ σo' vals _ h' hbv hrest =>
              have h1 := hstep_ww hmem h' { σo.world with accounts := acc }
              obtain ⟨hwo, hao⟩ := hstep_mem_ok hmem h'
              have hW' : Win f I b (k + 1) pk P env' { σo' with world := { σo.world with accounts := acc } } σo' := by
                refine ⟨hpk, hpe, fun p hp z hz => domAt_le (hsc p hp z hz), acc, by rw [hwo], ?_⟩
                rw [hwo]
                exact hA.mono fun t' k' ⟨a', ha', x', hx', hk⟩ =>
                  ⟨a', ha', x', (by rw [evalOp_frame hP hbb hs hbv (hsc (t', a') ha')]; exact hx'),
                    (by rw [uword_congr hao]; exact hk)⟩
              exact .step h1 hbv (body_dead hP hbb hr ss _ _ ts hg hk' (point_succ hP hbb hs hpi hbv) hW' hrest)
            | halt h' => exact .halt (hstep_ww hmem h' { σo.world with accounts := acc })
            | call hcs => exact (hnc hcs).elim
            | callHalt hcs => exact (hnc hcs).elim

end body

/-! ## The function -/

/-- What `deadOk` checks. -/
structure Spec (f f' : HFunc) : Prop where
  pre : hPre f = true
  params : f'.params = f.params
  blocks : List.Forall₂ (fun ob bb : HBlock => ob.id = bb.id ∧ ob.phis = bb.phis ∧ ob.term = bb.term ∧
    go f.decls false [] bb.body ob.body = true) f'.blocks f.blocks

theorem deadOk_spec {f f' : HFunc} (h : deadOk f f' = true) : Spec f f' := by
  simp only [deadOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hP, -⟩, hpar⟩, -⟩, hlen⟩, hall⟩ := h
  refine ⟨hP, hpar, List.forall₂_iff_zip.mpr ⟨hlen, fun hm => ?_⟩⟩
  have := hall _ hm
  simp only at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

section func

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

theorem oneBlock_dead {f f' : HFunc} (hS : Spec f f') {s : (HLang c I).BState} {n : Next (HLang c I)}
    (hbi : BlockInv f c.structs s.1 s.2.1 s.2.2.1) (h : OneBlock (HLang c I) C f' s n) : OneBlock (HLang c I) C f s n := by
  obtain ⟨env, prev, id, st⟩ := s
  have key : ∀ {ob : HBlock} {env₁ : HEnv} {bo : (HLang c I).BO}, hSyn.block? f' id = some ob →
      (HLang c I).enter env prev ob = some env₁ → ExecBodyO (HLang c I) C env₁ (hSyn.body ob) st bo →
      ∃ bb, hSyn.block? f id = some bb ∧ (HLang c I).enter env prev bb = some env₁ ∧ hSyn.term ob = hSyn.term bb ∧
        ExecBodyO (HLang c I) C env₁ (hSyn.body bb) st bo := by
    intro ob env₁ bo hob he hbody
    obtain ⟨bb, hbb, -, hphis, hterm, hgo⟩ := LsCover.find_cov hS.blocks (fun h => h.1) hob
    have he' : (HLang c I).enter env prev bb = some env₁ := by
      have : (HLang c I).enter env prev bb = (HLang c I).enter env prev ob := by
        simp only [Lang.enter, hSyn, hphis]
      rw [this]
      exact he
    exact ⟨bb, hbb, he', hterm, body_dead hS.pre hbb hbi.reach bb.body false [] ob.body hgo (k := 0) (by simp)
      (point_zero hS.pre hbi hbb he') (Win.refl st fun h => by cases h) hbody⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨bb, hbb, he', hterm, h'⟩ := key hb he hbody
    exact .goto hbb he' h' (hterm ▸ ht)
  | ret hb he hbody ht =>
    obtain ⟨bb, hbb, he', hterm, h'⟩ := key hb he hbody
    exact .ret hbb he' h' (hterm ▸ ht)
  | halt hb he hbody ht =>
    obtain ⟨bb, hbb, he', hterm, h'⟩ := key hb he hbody
    exact .halt hbb he' h' (hterm ▸ ht)
  | bodyHalt hb he hbody =>
    obtain ⟨bb, hbb, he', -, h'⟩ := key hb he hbody
    exact .bodyHalt hbb he' h'

theorem execBlocks_dead {f f' : HFunc} (hS : Spec f f') {s : (HLang c I).BState} {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C f' s o) : BlockInv f c.structs s.1 s.2.1 s.2.2.1 → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hbi
    have h₁' := oneBlock_dead hS hbi h₁
    exact .next h₁' (ih (oneBlock_inv hS.pre hbi h₁'))
  | done h₁ => exact fun hbi => .done (oneBlock_dead hS hbi h₁)

end func

/-- An accepted pair is a refinement, at every call relation: from the same arguments and state, the input's run is the
    output's. -/
theorem deadSim {f f' : HFunc} (h : deadOk f f' = true) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  have hS := deadOk_spec h
  intro C C' hC ρ args' args st' st o' ha hs hrun
  obtain ⟨og, ⟨e', env, he', hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) f' C C' hC ρ args' args st' st o' ha hs hrun
  obtain ⟨e₀, he₀, hP₀⟩ := LsCover.head_cov hS.blocks he'
  have hp₂ : H.bindVals c.structs {} f.params args = some env := by
    rw [← hS.params]
    exact hp
  have hid : hSyn.bid e' = hSyn.bid e₀ := hP₀.1
  rw [hid] at hr
  exact ⟨og, ⟨e₀, env, he₀, hp₂, execBlocks_dead hS hr (entry_inv hS.pre he₀ hp₂)⟩, hog⟩

end Fe.Sonatina.Stage3.Place.StoDead
