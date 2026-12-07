import Fe.Sonatina.Steps.SpillSteps

/-!
# `coalesce_copies` on `ExecSp`

The simulation of the input by the output, against runs with havocs: `kc_stmts_sp` takes a
derivation of the output block's statements to one of the input's.  A statement both blocks keep
steps on both, its calls answered by `CallLift`.  A window of the input's loads and stores is
the output's kept arithmetic and its `mcopy`: the output's havocs inside it move to its start
(the kept statements are pure), where the input's derivation havocs to the world the copy reads;
the input's stores run on that world (`win_exec`), and an input store that changes a protected
byte ends the run in the panic (`ExecSpBody.of_exec`), which the result relation allows.
-/

namespace Fe.Sonatina

open Ethereum Fe Fe.EVM Fe.Sonatina.Steps Fe.Sonatina.Check

section coalesce

variable {sig : Sigs} {syms : List String} {f f' : Func}

/-- The environment after statement `s'` of block `b` with results `vals`. -/
theorem bmid_step (hwf : f.wf sig syms = true) (F : KFacts f f') {b : Nat} {blk : Block}
    (hb : f.block? b = some blk) {ob : Block} (hob : ob ∈ f'.blocks) {k : Nat} {s' : Stmt}
    (hsk : blk.body[k]? = some s') (hsob : s' ∈ ob.body) {e' e : Env} (hm : BMid f f' e' e b k)
    {vals : List Val} (hiv : IntVals vals) (hl : s'.dsts.length = vals.length)
    (hpv : s'.inst.pure = true → pureVals e s'.inst = some vals) :
    BMid f f' ((s'.dsts.zip vals).foldl bindStep e') ((s'.dsts.zip vals).foldl bindStep e) b
      (k + 1) := by
  obtain ⟨hes, hds, hpi, hpu, hr⟩ := hm
  refine ⟨EnvSub.fold hes _, fun k' hk' => ?_, point_succ' hwf hb hsk hpi hiv hl,
    pureInv_stmt hwf F.valid F.ssa hb hr hsk hpu hpv hl, hr⟩
  obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hk'
  rcases fold_get_cases _ _ _ _ hv' with ⟨x, hx, rfl, _⟩ | ⟨he, _⟩
  · exact out_stmt_def hob hsob (List.of_mem_zip hx).1
  · exact hds k' (by rw [he]; rfl)

/-- A statement that is no call, run in related environments and worlds. -/
theorem stmt_sim {c : Ctx} {e' e : Env} (hes : EnvSub e' e) {s : Stmt}
    (hmach : s.inst.machine = true) {I : ExecutionEnv} {w' w : World} (hw : WRel w' w) :
    (∀ vals w₂', (runInst c e' s.inst).exec I w' = some (.ok (vals, w₂')) →
      ∃ w₂, (runInst c e s.inst).exec I w = some (.ok (vals, w₂)) ∧ WRel w₂' w₂) ∧
    (∀ ex, (runInst c e' s.inst).exec I w' = some (.error ex) →
      ∃ ey, (runInst c e s.inst).exec I w = some (.error ey) ∧ ExitRel ex ey) := by
  have h1 := (Approx.runInst hes (c' := c) (c := c) rfl s.inst hmach) I w' w hw
  constructor
  · intro vals w₂' hx
    rw [hx] at h1
    rcases hy : (runInst c e s.inst).exec I w with _ | (_ | ⟨vals₂, w₂⟩)
    · rw [hy] at h1; exact h1.elim
    · rw [hy] at h1; exact h1.elim
    · rw [hy] at h1
      obtain ⟨rfl, hw₂⟩ := h1
      exact ⟨w₂, rfl, hw₂⟩
  · intro ex hx
    rw [hx] at h1
    rcases hy : (runInst c e s.inst).exec I w with _ | (ey | ⟨vals₂, w₂⟩)
    · rw [hy] at h1; exact h1.elim
    · rw [hy] at h1; exact ⟨ey, rfl, h1⟩
    · rw [hy] at h1; exact h1.elim

/-- The arguments of a call, evaluated in related environments. -/
theorem args_sim {e' e : Env} (hes : EnvSub e' e) {args : List Operand} {I : ExecutionEnv}
    {w' w : World} (hw : WRel w' w) {vs : List Val}
    (hx : (args.mapM (evalOperand e')).exec I w' = some (.ok (vs, w'))) :
    ∃ w₂, (args.mapM (evalOperand e)).exec I w = some (.ok (vs, w₂)) ∧ WRel w' w₂ := by
  have h1 := (Approx.mapM' (Approx.evalOperand hes) args) I w' w hw
  rw [hx] at h1
  rcases hy : (args.mapM (evalOperand e)).exec I w with _ | (_ | ⟨vs₂, w₂⟩)
  · rw [hy] at h1; exact h1.elim
  · rw [hy] at h1; exact h1.elim
  · rw [hy] at h1
    obtain ⟨rfl, hw₂⟩ := h1
    exact ⟨w₂, rfl, hw₂⟩

/-- A copy that ends returns no values. -/
theorem mcopy_vals {c : Ctx} {env : Env} {d s : Operand} {L : Nat} {I : ExecutionEnv}
    {w w' : World} {vals : List Val}
    (h : (runInst c env (.evm .mcopy [d, s, .imm 256 L])).exec I w = some (.ok (vals, w'))) :
    vals = [] := by
  have hb : ∀ x : FeM (List Val), (x >>= fun vs => (pure vs : FeM (List Val))) = x := fun x =>
    bind_pure x
  rcases hd : intVal env d with _ | ⟨bd, xd⟩
  · have := exec_mcopy_stuck (L := L) (s := s) c (Or.inl hd) (fun vs => (pure vs : FeM (List Val))) I w
    rw [hb] at this; rw [this] at h; cases h
  rcases hs : intVal env s with _ | ⟨bs, xs⟩
  · have := exec_mcopy_stuck (L := L) (d := d) c (Or.inr hs) (fun vs => (pure vs : FeM (List Val))) I w
    rw [hb] at this; rw [this] at h; cases h
  by_cases hbig : 0 < L % W256 ∧ (W256 < xd % W256 + L % W256 ∨ W256 < xs % W256 + L % W256)
  · have := exec_mcopy_big c hd hs hbig (fun vs => (pure vs : FeM (List Val))) I w
    rw [hb] at this; rw [this] at h; cases h
  · have := exec_mcopy c hd hs hbig (fun vs => (pure vs : FeM (List Val))) I w
    rw [hb] at this
    rw [this] at h
    simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1.symm

/-- The kept statements of a window are arithmetic, hence pure. -/
theorem keptOk_pure (X : KCtx) : ∀ (ws ks : List Stmt), X.keptOk ks ws = true →
    ∀ k ∈ ks, k.inst.pure = true
  | _, [], _, k, hk => absurd hk (List.not_mem_nil)
  | [], k1 :: ks, h, _, _ => by simp [KCtx.keptOk] at h
  | w :: ws, k1 :: ks, h, k, hk => by
    simp only [KCtx.keptOk] at h
    split at h
    · next hmatch =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
      obtain ⟨rfl, harith⟩ := hmatch
      rcases List.mem_cons.mp hk with rfl | hk
      · obtain ⟨op, a, b, x, ty, hi, -⟩ := isArith_spec harith
        rw [hi]; rfl
      · exact keptOk_pure X ws ks h k hk
    · simp only [Bool.and_eq_true] at h
      exact keptOk_pure X ws (k1 :: ks) h.2 k hk

/-- The statements of a window are no calls. -/
theorem win_noncall {X : KCtx} {win : List Stmt} {mc : Stmt} {bs bd : Option Nat} {ks kd : Nat}
    (W : WinFacts X win mc bs bd ks kd) : ∀ st ∈ win, ∀ g args, st.inst ≠ .call g args := by
  intro st hst g args hcall
  rcases W.shape st hst with h | h | h
  · obtain ⟨⟨a, r⟩, hl⟩ := Option.isSome_iff_exists.mp h
    rw [(asLoad_spec hl).1] at hcall; cases hcall
  · obtain ⟨⟨a, v⟩, hl⟩ := Option.isSome_iff_exists.mp h
    rw [(asStore_spec hl).1] at hcall; cases hcall
  · obtain ⟨op, a, b, x, ty, hi, -⟩ := isArith_spec h
    rw [hi] at hcall; cases hcall

/-- The copy writes at an immediate address below `64` where a statement of its window does: its
    destination is the first store's address, and a window writes only by its stores. -/
theorem win_slot {X : KCtx} {win : List Stmt} {mc : Stmt} {bs bd : Option Nat} {ks kd : Nat}
    (W : WinFacts X win mc bs bd ks kd) : win.any Stmt.slotWrite = mc.slotWrite := by
  cases hm : mc.slotWrite
  · cases hw : win.any Stmt.slotWrite
    · rfl
    · rw [W.slot hw] at hm; cases hm
  · obtain ⟨sa, ra, da, va, -, hda, hmc⟩ := W.copy
    obtain ⟨st, hst, hsa⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hda)
    have hi := (asStore_spec hsa).1
    refine List.any_eq_true.mpr ⟨st, hst, ?_⟩
    have : st.slotWrite = mc.slotWrite := by
      rw [hmc]; simp [Stmt.slotWrite, Inst.memDest, EvmOp.destArg, hi]
    rw [this, hm]

/-- An output block's statements against the input block's, from point `k`: the input's run after
    a slot havoc at its front where one may come (a window's copy reads after the output's havocs
    over its kept arithmetic, which the input has before the window's first load). -/
theorem kc_stmts_sp (hwf : f.wf sig syms = true) (F : KFacts f f') {E : SpEnv} {Cl' Cl : SpCallRel}
    (hcall : CallLift Cl' Cl) {fn : String} {inh : List Nat} {b : Nat} {blk : Block}
    (hb : f.block? b = some blk) {ob : Block} (hob : ob ∈ f'.blocks) :
    ∀ (n : Nat) (is os : List Stmt) (k : Nat) (e' e : Env) (sl : Bool), blk.body.drop k = is →
      k ≤ blk.body.length → (KCtx.of f f').cbodyOk n os is = true → (∀ s ∈ os, s ∈ ob.body) →
      BMid f f' e' e b k → ∀ w' w, WRel w' w → ∀ out',
      ExecSpBody E Cl' fn inh sl e' os w' out' →
        ∃ w₀ out, SlotHavoc E fn inh w w₀ ∧ (sl = false → w₀ = w) ∧
          ExecSpBody E Cl fn inh sl e is w₀ out ∧
          SpResV (fun e₂' e₂ => BMid f f' e₂' e₂ b blk.body.length) out' out
  | _, [], os, k, e', e, sl, hd, hk, hok, _, hm, w', w, hw, out', D => by
    have hkl : k = blk.body.length := by
      have := List.drop_eq_nil_iff.mp hd; omega
    subst hkl
    cases os with
    | nil =>
      obtain ⟨w1, hv, rfl⟩ := ExecSpBody.nil_inv D
      obtain ⟨w1i, hvi, hw1⟩ := WRel.havoc hw hv
      exact ⟨w, _, Havoc.refl _ _ _, fun _ => rfl, .havoc hvi .nil, Or.inr ⟨hm, hw1⟩⟩
    | cons _ _ => simp [KCtx.cbodyOk] at hok
  | 0, _ :: _, _, _, _, _, _, _, _, hok, _, _, _, _, _, _, _ => by simp [KCtx.cbodyOk] at hok
  | n + 1, i :: is, os, k, e', e, sl, hd, hk, hok, hin, hm, w', w, hw, out', D => by
    have hlt : k < blk.body.length := by
      rcases Nat.lt_or_ge k blk.body.length with h | h
      · exact h
      · rw [List.drop_eq_nil_of_le h] at hd; cases hd
    unfold KCtx.cbodyOk at hok
    simp only [Bool.or_eq_true] at hok
    rcases hok with hsame | hwin
    · -- the same statement on both sides
      cases os with
      | nil => simp at hsame
      | cons s' os' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsame
      obtain ⟨hsi, hok⟩ := hsame
      subst hsi
      have hsk : blk.body[k]? = some s' := by
        rw [List.drop_eq_getElem_cons hlt] at hd
        simp only [List.cons.injEq] at hd
        rw [List.getElem?_eq_getElem hlt, hd.1]
      have hdk : blk.body.drop (k + 1) = is := by
        rw [List.drop_eq_getElem_cons hlt] at hd
        simp only [List.cons.injEq] at hd
        exact hd.2
      have hmach : s'.inst.machine = true :=
        Func.machine_block (Func.wf_machine hwf) hb s' (List.mem_of_getElem? hsk)
      have hsob : s' ∈ ob.body := hin s' (List.mem_cons_self ..)
      have hin' : ∀ s ∈ os', s ∈ ob.body := fun s hs => hin s (List.mem_cons_of_mem _ hs)
      have hes := hm.1
      have hint := hm.2.2.1.1.int
      by_cases hc : ∀ g args, s'.inst ≠ .call g args
      · obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_nc D hc
        obtain ⟨w1i, hvi, hw1⟩ := WRel.havoc hw hv
        obtain ⟨hsv, hse⟩ := stmt_sim (c := E.c) hes hmach (I := E.I) hw1
        rcases hcase with ⟨vals, w2, w2', env₂', hr', hk', hb', hs', hsl', D'⟩ | ⟨ex, hr', rfl⟩ |
          ⟨vals, w2, hr', hnk, rfl⟩
        · obtain ⟨w2i, hx, hw2⟩ := hsv vals w2 hr'
          have hiv := returns_runInst hint E.c s'.inst hmach E.I _ _ _ hx
          have hb2 := (bind_rel e' e s'.dsts vals) E.I w2 w2i hw2
          rw [hb'] at hb2
          rcases hy : (bind e s'.dsts vals).exec E.I w2i with _ | (_ | ⟨env₂, w3i⟩)
          · rw [hy] at hb2; exact hb2.elim
          · rw [hy] at hb2; exact hb2.elim
          rw [hy] at hb2
          obtain ⟨⟨hl, rfl, rfl⟩, hw3⟩ := hb2
          obtain rfl := (bind_world hy).1
          have hpv : s'.inst.pure = true → pureVals e s'.inst = some vals := fun hp => by
            rw [runInst_pure _ _ _ hp] at hx
            cases hq : pureVals e s'.inst with
            | none => simp [hq, lift, stuck] at hx
            | some v =>
              simp only [hq, lift, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq,
                Prod.mk.injEq] at hx
              rw [hx.1]
          have hbm := bmid_step hwf F hb hob hsk hsob hm hiv hl hpv
          obtain ⟨w4i, hs4, hsl4, hw4⟩ := WRel.slotHavoc id hw3 hs' hsl'
          obtain ⟨w₀, out, hfr, hfrc, hout, hres⟩ := kc_stmts_sp hwf F hcall hb hob n is os' (k + 1)
            _ _ _ hdk (by omega) hok hin' hbm _ _ hw4 _ D'
          refine ⟨w, out, Havoc.refl _ _ _, fun _ => rfl, .havoc hvi (.step hc hx
            (Kept.wrel hw1 hw2 hk') hy (hs4.trans hfr) (fun h => ?_) hout), hres⟩
          rw [hfrc h, hsl4 h]
        · obtain ⟨ey, hx, hee⟩ := hse ex hr'
          exact ⟨w, _, Havoc.refl _ _ _, fun _ => rfl, .havoc hvi (.exit hc hx), Or.inr hee⟩
        · obtain ⟨w2i, hx, hw2⟩ := hsv vals w2 hr'
          exact ⟨w, _, Havoc.refl _ _ _, fun _ => rfl,
            .havoc hvi (.clobber hc hx (Kept.wrel_not hw1 hw2 hnk)), SpResV.panic _⟩
      · push Not at hc
        obtain ⟨g, args, hi⟩ := hc
        obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_call D hi
        obtain ⟨w1i, hvi, hw1⟩ := WRel.havoc hw hv
        rcases hcase with ⟨vs, vals, ws, w2, w2', env₂', ha, hws, hdis, hg, hb', hs', hsl', D'⟩ |
          ⟨vs, ws, ex, ha, hws, hdis, hg, rfl⟩
        · obtain ⟨w₁', hxa, hwa⟩ := args_sim hes hw1 ha
          rw [QuietM.world (QuietM.mapM (QuietM.evalOperand e) args) hxa] at hxa
          have hvsi := returns_evalOperands hint args E.I _ _ _ hxa
          obtain ⟨r, hr, hres, hintr⟩ := hcall _ _ _ _ _ hg _ hw1 hvsi
          rcases hres with rfl | hres
          · exact ⟨w, _, Havoc.refl _ _ _, fun _ => rfl, .havoc hvi (.callExit hi hxa hws hdis hr),
              SpResV.panic _⟩
          rcases r with ex | ⟨vals₂, w2i⟩
          · exact hres.elim
          obtain ⟨rfl, hw2⟩ := hres
          have hiv := hintr _ _ rfl
          have hb2 := (bind_rel e' e s'.dsts vals) E.I w2 w2i hw2
          rw [hb'] at hb2
          rcases hy : (bind e s'.dsts vals).exec E.I w2i with _ | (_ | ⟨env₂, w3i⟩)
          · rw [hy] at hb2; exact hb2.elim
          · rw [hy] at hb2; exact hb2.elim
          rw [hy] at hb2
          obtain ⟨⟨hl, rfl, rfl⟩, hw3⟩ := hb2
          obtain rfl := (bind_world hy).1
          have hbm := bmid_step hwf F hb hob hsk hsob hm hiv hl
            (fun hp => by rw [hi] at hp; simp [Inst.pure] at hp)
          obtain ⟨w4i, hs4, hsl4, hw4⟩ := WRel.slotHavoc id hw3 hs' hsl'
          obtain ⟨w₀, out, hfr, hfrc, hout, hres⟩ := kc_stmts_sp hwf F hcall hb hob n is os' (k + 1)
            _ _ _ hdk (by omega) hok hin' hbm _ _ hw4 _ D'
          refine ⟨w, out, Havoc.refl _ _ _, fun _ => rfl, .havoc hvi (.call hi hxa hws hdis hr hy
            (hs4.trans hfr) (fun h => ?_) hout), hres⟩
          rw [hfrc h, hsl4 h]
        · obtain ⟨w₁', hxa, hwa⟩ := args_sim hes hw1 ha
          rw [QuietM.world (QuietM.mapM (QuietM.evalOperand e) args) hxa] at hxa
          have hvsi := returns_evalOperands hint args E.I _ _ _ hxa
          obtain ⟨r, hr, hres, -⟩ := hcall _ _ _ _ _ hg _ hw1 hvsi
          rcases hres with rfl | hres
          · exact ⟨w, _, Havoc.refl _ _ _, fun _ => rfl, .havoc hvi (.callExit hi hxa hws hdis hr),
              SpResV.panic _⟩
          rcases r with ey | ⟨vals₂, w2i⟩
          · exact ⟨w, _, Havoc.refl _ _ _, fun _ => rfl, .havoc hvi (.callExit hi hxa hws hdis hr),
              Or.inr hres⟩
          · exact hres.elim
    · -- a window, its kept arithmetic and its copy
      obtain ⟨m, hmr, hwin⟩ := List.any_eq_true.mp hwin
      have hmlt : m < is.length := List.mem_range.mp hmr
      split at hwin
      · next mc hmc =>
        simp only [Bool.and_eq_true] at hwin
        obtain ⟨⟨hrun, hkept⟩, hrest⟩ := hwin
        obtain ⟨kk, hmc, hkept, hrest⟩ : ∃ kk, os[kk]? = some mc ∧
            (KCtx.of f f').keptOk (os.take kk) ((i :: is).take (m + 2)) = true ∧
            (KCtx.of f f').cbodyOk n (os.drop (kk + 1)) ((i :: is).drop (m + 2)) = true :=
          ⟨_, hmc, hkept, hrest⟩
        obtain ⟨bs, bd, ks, kd, W⟩ := runOk_spec hrun
        have hd' : blk.body.drop k = (i :: is).take (m + 2) ++ (i :: is).drop (m + 2) := by
          rw [hd, List.take_append_drop]
        have hwl : ((i :: is).take (m + 2)).length = m + 2 := by simp; omega
        have hd2 : blk.body.drop (k + ((i :: is).take (m + 2)).length) =
            (i :: is).drop (m + 2) := by
          rw [hwl, ← List.drop_drop, hd]
        have hk2 : k + ((i :: is).take (m + 2)).length ≤ blk.body.length := by
          have := congrArg List.length hd
          simp only [List.length_drop, List.length_cons] at this
          omega
        have hlt' := (List.getElem?_eq_some_iff.mp hmc).1
        have hdrop : os.drop kk = mc :: os.drop (kk + 1) := by
          rw [List.drop_eq_getElem_cons hlt', (List.getElem?_eq_some_iff.mp hmc).2]
        have hos : os = os.take kk ++ mc :: os.drop (kk + 1) := by
          conv_lhs => rw [← List.take_append_drop kk os, hdrop]
        have hinkept : ∀ s ∈ os.take kk, s ∈ ob.body := fun s hs => hin s (List.mem_of_mem_take hs)
        have hinrest : ∀ s ∈ os.drop (kk + 1), s ∈ ob.body := fun s hs =>
          hin s (List.mem_of_mem_drop hs)
        obtain ⟨sa, ra, da, va, hsa0, hda0, hmcdef⟩ := W.copy
        have hmcn : ∀ g args, mc.inst ≠ .call g args := fun g args h => by
          rw [hmcdef] at h; cases h
        have hslw := win_slot W
        have hwne : (i :: is).take (m + 2) ≠ [] := by simp
        -- what the copy keeps, every statement of the window keeps
        have hQ : ∀ st ∈ (i :: is).take (m + 2), ∀ b, KeptBy E fn inh mc b →
            KeptBy E fn inh st b := by
          intro st hst b' hb'
          rcases hb' with h | h | ⟨hs0, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · refine Or.inr (Or.inr ⟨?_, h⟩)
            rw [← hslw] at hs0
            cases hx : st.slotWrite
            · rfl
            · exact absurd hx (List.any_eq_false.mp hs0 st hst)
        rw [hos] at D
        obtain ⟨w1, e1', hv1, hv1r, hrunk, D1⟩ := ExecSpBody.pure_prefix (fun _ _ => stuck) sl
          (os.take kk) (mc :: os.drop (kk + 1)) e' w' out' (keptOk_pure _ _ _ hkept) D
        obtain ⟨w2, hv2, hcase⟩ := ExecSpBody.cons_nc D1 hmcn
        obtain ⟨wi, hvi, hvir, hwi⟩ := WRel.havoc_c (c := sl) hw (hv1.trans hv2.slot)
          fun h => (hv1r h).trans hv2
        have hwex := win_exec hwf F (fun _ _ => stuck) E.c hb hob hd' W hm hkept hinkept E.I w2 wi
          hwi
        have hwnc := win_noncall W
        rcases hcase with ⟨vals, w3, w3', env₃', hr', hk', hb', hs', hsl', D'⟩ | ⟨ex, hr', rfl⟩ |
          ⟨vals, w3, hr', hnk, rfl⟩
        · -- the copy steps
          have hbm : (runBodyO (fun _ _ => stuck) E.c e1' [mc]).exec E.I w2 =
              some (.ok (env₃', w3)) := by
            simp only [runBodyO, runStmtO_inst hmcn, Fe.M.exec_bind, hr', hb', Fe.M.exec_pure]
          have hout_run : (runBodyO (fun _ _ => stuck) E.c e' (os.take kk) >>= fun e₁' =>
              runBodyO (fun _ _ => stuck) E.c e₁' [mc]).exec E.I w2 = some (.ok (env₃', w3)) := by
            rw [Fe.M.exec_bind, hrunk w2]; exact hbm
          rw [hout_run] at hwex
          obtain ⟨e₂, w₁, hwrun, hmid, hw₁⟩ := hwex
          obtain ⟨ow, Dw, hresw⟩ := ExecSpBody.of_exec (E := E) (f := fn) (inh := inh) Cl
            (fun _ _ => stuck) sl ((i :: is).take (m + 2)) e wi e₂ w₁ hwnc hQ hwrun
          obtain ⟨w₁', hs₁, hsl₁, hw₁'⟩ := WRel.slotHavoc id hw₁ hs' hsl'
          obtain ⟨w₀, out, hfr, hfrc, Dr, hres⟩ := kc_stmts_sp hwf F hcall hb hob n
            ((i :: is).drop (m + 2)) (os.drop (kk + 1)) (k + ((i :: is).take (m + 2)).length) env₃'
            e₂ _ hd2 hk2 hrest hinrest hmid w3' w₁' hw₁' out' D'
          have hsla : slAfter sl ((i :: is).take (m + 2)) = (sl && !mc.slotWrite) := by
            rw [slAfter, hslw]
          rcases hresw with ⟨rfl, -⟩ | rfl
          · have Dw' := Dw.slot_end hwne e₂ w₁ w₀ rfl (hs₁.trans hfr) fun h => by
              rw [hsla] at h; rw [hfrc h, hsl₁ h]
            obtain ⟨wf, hf, hfc, Df⟩ := ExecSpBody.front (sl := sl) (env := e) hvi hvir
              (by
                have := ExecSpBody.append_ok Dw' e₂ w₀ _ out rfl (by rw [hsla]; exact Dr)
                rwa [List.take_append_drop] at this)
            exact ⟨wf, out, hf, hfc, Df, hres⟩
          · obtain ⟨wf, hf, hfc, Df⟩ := ExecSpBody.front (sl := sl) (env := e) hvi hvir
              (by
                have := ExecSpBody.append_err Dw _ ((i :: is).drop (m + 2)) rfl
                rwa [List.take_append_drop] at this)
            exact ⟨wf, _, hf, hfc, Df, SpResV.panic _⟩
        · -- the copy exits: it does not
          have hbm : (runBodyO (fun _ _ => stuck) E.c e1' [mc]).exec E.I w2 =
              some (.error ex) := by
            simp only [runBodyO, runStmtO_inst hmcn, Fe.M.exec_bind, hr']
          have hout_run : (runBodyO (fun _ _ => stuck) E.c e' (os.take kk) >>= fun e₁' =>
              runBodyO (fun _ _ => stuck) E.c e₁' [mc]).exec E.I w2 = some (.error ex) := by
            rw [Fe.M.exec_bind, hrunk w2]; exact hbm
          rw [hout_run] at hwex
          exact hwex.elim
        · -- the copy changes a byte it keeps: so does a statement of the input
          have hvals : vals = [] := mcopy_vals (by rw [hmcdef] at hr'; exact hr')
          subst hvals
          have hbm : (runBodyO (fun _ _ => stuck) E.c e1' [mc]).exec E.I w2 =
              some (.ok (e1', w3)) := by
            have hmcd : mc.dsts = [] := by rw [hmcdef]
            simp only [runBodyO, runStmtO_inst hmcn, Fe.M.exec_bind, hr', hmcd, bind,
              List.length_nil, beq_self_eq_true, ↓reduceIte, List.zip_nil_left, List.foldl_nil,
              Fe.M.exec_pure]
          have hout_run : (runBodyO (fun _ _ => stuck) E.c e' (os.take kk) >>= fun e₁' =>
              runBodyO (fun _ _ => stuck) E.c e₁' [mc]).exec E.I w2 = some (.ok (e1', w3)) := by
            rw [Fe.M.exec_bind, hrunk w2]; exact hbm
          rw [hout_run] at hwex
          obtain ⟨e₂, w₁, hwrun, hmid, hw₁⟩ := hwex
          obtain ⟨ow, Dw, hresw⟩ := ExecSpBody.of_exec (E := E) (f := fn) (inh := inh) Cl
            (fun _ _ => stuck) sl ((i :: is).take (m + 2)) e wi e₂ w₁ hwnc hQ hwrun
          rcases hresw with ⟨rfl, hk⟩ | rfl
          · exact absurd hk (Kept.wrel_not hwi hw₁ hnk)
          · obtain ⟨wf, hf, hfc, Df⟩ := ExecSpBody.front (sl := sl) (env := e) hvi hvir
              (by
                have := ExecSpBody.append_err Dw _ ((i :: is).drop (m + 2)) rfl
                rwa [List.take_append_drop] at this)
            exact ⟨wf, _, hf, hfc, Df, SpResV.panic _⟩
      · cases hwin

/-- Statements `cbodyOk` relates: the input's write at an immediate address below `64` where the
    output's does. -/
theorem cbodyOk_slot {X : KCtx} :
    ∀ (n : Nat) (os is : List Stmt), X.cbodyOk n os is = true →
      is.any Stmt.slotWrite = true → os.any Stmt.slotWrite = true
  | _, [], [], _, h => by simp at h
  | _, _ :: _, [], hok, _ => by simp [KCtx.cbodyOk] at hok
  | 0, _, _ :: _, hok, _ => by simp [KCtx.cbodyOk] at hok
  | n + 1, os, i :: is, hok, h => by
    unfold KCtx.cbodyOk at hok
    simp only [Bool.or_eq_true] at hok
    rcases hok with hsame | hwin
    · cases os with
      | nil => simp at hsame
      | cons o os' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsame
        obtain ⟨rfl, hok⟩ := hsame
        simp only [List.any_cons, Bool.or_eq_true] at h ⊢
        exact h.imp_right (cbodyOk_slot n os' is hok)
    · obtain ⟨m, -, hwin⟩ := List.any_eq_true.mp hwin
      split at hwin
      · next mc hmc =>
        simp only [Bool.and_eq_true] at hwin
        obtain ⟨⟨hrun, -⟩, hrest⟩ := hwin
        obtain ⟨bs, bd, ks, kd, W⟩ := runOk_spec hrun
        have hmo : mc ∈ os := List.mem_of_getElem? hmc
        rw [← List.take_append_drop (m + 2) (i :: is), List.any_append, Bool.or_eq_true] at h
        rcases h with h | h
        · exact List.any_eq_true.mpr ⟨mc, hmo, by rw [← win_slot W]; exact h⟩
        · obtain ⟨o, ho, ho'⟩ := List.any_eq_true.mp (cbodyOk_slot n _ _ hrest h)
          exact List.any_eq_true.mpr ⟨o, List.mem_of_mem_drop ho, ho'⟩
      · cases hwin

/-- Entering an output block of a reachable id against the input's. -/
theorem enter_sim (hwf : f.wf sig syms = true) (F : KFacts f f') {b : Nat} {ob ib : Block}
    (hobm : ob ∈ f'.blocks) (hib : f.block? b = some ib) (hph : ob.phis = ib.phis)
    {env' env : Env} {prev : Option Nat} (hes : EnvSub env' env) (hds : DomSub f' env')
    (hbi : BlockInv f (domTree f) (env, prev, b)) (hbp : BlockPure f (domTree f) (env, prev, b))
    {I : ExecutionEnv} {w' w : World} {env₁' : Env}
    (he' : (enter env' prev ob).exec I w' = some (.ok (env₁', w'))) :
    ∃ e₁, (enter env prev ib).exec I w = some (.ok (e₁, w)) ∧ BMid f f' env₁' e₁ b 0 := by
  rw [enter_eq] at he'
  cases hen : enterOpt env' prev ob with
  | none => rw [hen] at he'; simp [lift, stuck] at he'
  | some e =>
    rw [hen] at he'
    simp only [lift, Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq,
      and_true] at he'
    subst he'
    have hen' : enterOpt env' prev ib = some e := by
      unfold enterOpt at hen ⊢; rw [← hph]; exact hen
    obtain ⟨e₁, he₁, hes₁, hk⟩ := enterOpt_sub hes hen'
    have hex : (enter env prev ib).exec I w = some (.ok (e₁, w)) := by
      rw [enter_eq, he₁]; simp [lift, Fe.M.exec_pure]
    refine ⟨e₁, hex, hes₁, fun k hk' => ?_, (point_zero hwf F.valid hbi hib) I w e₁ w hex,
      (pureInv_enter hwf F.valid F.ssa hbi hbp hib) I w e₁ w hex, hbi.2.2.1⟩
    rcases hk k hk' with h | h
    · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp h
      rw [← hph] at hφ
      exact defsOf_isSome (phi_def hobm hφ)
    · exact hds k h

/-- `BR` is a simulation of the input by the output of a `coalesce_copies` check. -/
theorem kc_sim_sp (hwf : f.wf sig syms = true) (F : KFacts f f') {E : SpEnv} {Cl' Cl : SpCallRel}
    (hcall : CallLift Cl' Cl) (hname : f'.name = f.name) : SimSp E Cl' Cl f' f (BR f f') := by
  rintro ⟨env', prev', b⟩ ⟨env, prev, b₀⟩ hR inh w' w hw r'
    ⟨ob, env₁', hob, he', w₀', hs₀', out, hbody', hterm'⟩
  obtain ⟨hbb, hes, hds, hbi, hbp⟩ := hR
  simp only [Prod.mk.injEq] at hbb
  obtain ⟨rfl, rfl⟩ := hbb
  simp only at hes hds hbi hbp hob he' ⊢
  have hobm := List.mem_of_find?_eq_some hob
  obtain ⟨ib, hib, _, hph, hterm, hbody⟩ := kc_block F hob hbi.2.2.1
  obtain ⟨e₁, hex, hmid₀⟩ := enter_sim hwf F hobm hib hph hes hds hbi hbp he'
  obtain ⟨w₀i, hs₀i, hw₀⟩ := WRel.havoc hw hs₀'
  obtain ⟨w₀, out_in, hfr, -, hbody_in, hres⟩ := kc_stmts_sp hwf F hcall hib hobm
    (ib.body.length + 1) ib.body ob.body 0 env₁' e₁ true rfl (Nat.zero_le _) hbody (fun _ h => h)
    hmid₀ w₀' w₀i hw₀ out hbody'
  have hbody_in : ExecSpBody E Cl f.name inh true e₁ ib.body w₀ out_in := by
    rw [← hname]; exact hbody_in
  have hs₀ : SlotHavoc E f.name inh w w₀ := by rw [← hname]; exact hs₀i.trans hfr
  have hsf : ib.slotFree = false → ob.slotFree = false := fun h => by
    unfold Block.slotFree at h ⊢
    rw [hterm]
    cases hi : ib.body.any Stmt.slotWrite
    · rw [hi] at h; simp only [Bool.not_false, Bool.true_and] at h; simp [h]
    · simp [cbodyOk_slot _ _ _ hbody hi]
  rcases out with ex | ⟨e₂', w₂'⟩
  · simp only at hterm'
    subst hterm'
    rcases hres with rfl | hres
    · exact Or.inl (.bodyExit hib hex hs₀ hbody_in)
    · rcases out_in with ey | ⟨a, wa⟩
      · exact Or.inr ⟨ey, .bodyExit hib hex hs₀ hbody_in, hres⟩
      · exact hres.elim
  · simp only at hterm'
    rcases hres with rfl | hres
    · exact Or.inl (.bodyExit hib hex hs₀ hbody_in)
    rcases out_in with ey | ⟨e₂, w₂⟩
    · exact hres.elim
    obtain ⟨hmid, hw₂⟩ := hres
    obtain ⟨hes₂, hds₂, hpi₂, hpu₂, hr₂⟩ := hmid
    rw [hname] at hterm'
    obtain ⟨w₃', hs₂', hsf', hterm'⟩ := hterm'
    obtain ⟨w₂i, hs₂, hsf₂, hw₂i⟩ := WRel.slotHavoc hsf hw₂ hs₂' hsf'
    have hdef : ∀ op ∈ ib.term.args, ∃ v, intVal e₂ op = some v := fun op hop => by
      obtain ⟨n, hn⟩ := term_defined hwf F.ssa hib hr₂ hpi₂ op hop
      exact ⟨_, hn⟩
    have happ : Approx (NextTgt (fun a b => a = e₂' ∧ b = e₂) fun d' d => d' = d)
        (runTerm e₂' ib.term) (runTerm e₂ ib.term) :=
      Approx.mono (approx_runTerm _ hes₂ ib.term ib.term (termRel_refl _) hdef) fun n' n h => by
        cases n' <;> cases n <;> simp only [NextTgt] at h ⊢
        · exact ⟨h.1, by simpa using h.2⟩
        · exact h
    rw [hterm] at hterm'
    have ht := happ E.I w₃' w₂i hw₂i
    rw [hterm'] at ht
    rcases r' with ex | ⟨n', w₁'⟩
    · rcases hx : (runTerm e₂ ib.term).exec E.I w₂i with _ | (ey | ⟨n, w₃⟩)
      · rw [hx] at ht; exact ht.elim
      · rw [hx] at ht
        exact Or.inr ⟨ey, .termExit hib hex hs₀ hbody_in hs₂ hsf₂ hx, ht⟩
      · rw [hx] at ht; exact ht.elim
    · rcases hx : (runTerm e₂ ib.term).exec E.I w₂i with _ | (ey | ⟨n, w₃⟩)
      · rw [hx] at ht; exact ht.elim
      · rw [hx] at ht; exact ht.elim
      rw [hx] at ht
      obtain ⟨hn, hw₃⟩ := ht
      obtain ⟨rfl, hnok⟩ := runTerm_okQ e₂ ib.term E.I w₂i n w₃ hx
      have hok := (returns_runTerm hpi₂.1.int ib.term) E.I _ _ _ hx
      right
      cases n' with
      | goto e₃ d' =>
        cases n with
        | goto e₄ d =>
          simp only [NextTgt] at hn
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hn
          obtain ⟨-, hd⟩ := hok
          exact ⟨(e₄, some b, d'), w₃, fun out h => .goto hib hex hs₀ hbody_in hs₂ hsf₂ hx h,
            ⟨rfl, hes₂, hds₂, blockInv_of_point F.valid hib hr₂ hpi₂ hd,
              fun pblk hp => by rw [hib] at hp; cases hp; exact hpu₂⟩, hw₃⟩
        | done v => exact hn.elim
      | done v' =>
        cases n with
        | goto e₄ d => exact hn.elim
        | done v =>
          simp only [NextTgt] at hn
          subst hn
          exact ⟨w₃, .done hib hex hs₀ hbody_in hs₂ hsf₂ hx, hw₃, hok⟩

/-- A function a `coalesce_copies` check accepts is simulated by the input. -/
theorem kc_funcSim (hwf : f.wf sig syms = true) (F : KFacts f f') (E : SpEnv) :
    f'.name = f.name → ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSp E Cl' Cl f' f R :=
  fun hname => ⟨BR f f', fun Cl' Cl hcall => ⟨F.params, kc_sim_sp hwf F hcall hname,
    fun entry' he' => by
      obtain ⟨e, he, hid⟩ := kc_head F he'
      refine ⟨e, he, fun args hargs I w w₁ env hb => ?_⟩
      have hbi := (entry_inv hwf F.valid he hargs) I w env w₁ hb
      have hfold := (returns_bind {} f.params args) I w env w₁ hb
      rw [hid]
      refine ⟨rfl, EnvSub.refl _, fun k hk => ?_, hbi, trivial⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
      rw [hfold.2] at hv
      rcases fold_get_cases _ _ _ _ hv with ⟨x, hx, rfl, _⟩ | ⟨he₀, _⟩
      · exact defsOf_isSome (param_def (F.params ▸ (List.of_mem_zip hx).1))
      · simp at he₀⟩⟩

theorem coalesceCopies_stepSp : StepSp .coalesceCopies :=
  StepSp.of_func fun _ _ _ E f _ s _ _ hw h hname => by
    simp only [Steps.checkFunc, Bool.and_eq_true] at h
    obtain ⟨R, hR⟩ := kc_funcSim hw (checkCoalesce_facts h.2) E hname
    exact ⟨R, fun Cl' Cl hcl _ => hR Cl' Cl hcl⟩

end coalesce

end Fe.Sonatina
