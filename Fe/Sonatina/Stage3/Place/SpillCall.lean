import Fe.Sonatina.Stage3.Place.SpillDefs

/-!
# The call pattern against `ExecSp`

The machine call's result is one `ExecSp` allows: the callee's run `Cl (inh ++ ws)` (`CallPSp`),
from words `ws` of the caller's reserve that its footprint misses.  The callee gets the caller's
ghost, with its protected words and the caller's, and returns a ghost with the blocks the caller
did not have dropped (`FRelSp`); a callee of the summary of rule E returns the free pointer where
the call found it.
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-- What a call statement's step gives, for the machine's result `r` of it: H halts in an outcome
    that excuses it, or both go on, related at the point after it, the ghost extended by the
    callee's heap blocks and the blocks the caller had. -/
def CallOk (P : HSection) (I : Fe.EVM.Env) (S : SecFacts) (F : Frame) (g : Ghost) (hst : H.State)
    (w : World) (envH : HEnv) (s : HStmt) (L' : List Nat) (r : Except (Exit World) (Env × World)) :
    Prop :=
  (∃ o, (∀ rest, ExecBody P I envH (s :: rest) hst (.halt o)) ∧ Excuses o r) ∨
  ∃ envM' w', r = .ok (envM', w') ∧ ∃ envH' hst' g', Inv S hst' w' g' ∧
    EnvRel S.z F g' hst' envH' envM' L' ∧ GhostLe F.fpf g g' hst hst' ∧
    (∀ rest o, ExecBody P I envH' rest hst' o → ExecBody P I envH (s :: rest) hst o) ∧
    (∀ b, g'.live b → g'.heap b ∨ (b < hst.blocks.size ∧ g.live b)) ∧
    ∀ callee args, s.inst = .base (.call callee args) → F.keeps.contains callee = true →
      fpWord w'.memory = fpWord w.memory

/-- A word of a range is disjoint from what the range is. -/
theorem Disj.of_word {r s : Nat × Nat} {x : Nat} (h : Disj r s) (hx : r.1 ≤ x ∧ x + 32 ≤ r.2) :
    Disj (x, x + 32) s := by
  unfold Disj at *; simp only at *; omega

/-- The block an argument points into misses the callee's footprint or is a heap block (rule S7's
    A2 at the call). -/
theorem argDisj_of {g : Ghost} {hst : H.State} {R : NatMap Range} {fpf fpf' : List Range}
    {os : List Nat} {v : H.Val} (h : OrigOk g hst R fpf os v) (hfp : ∀ r ∈ fpf', r ∈ fpf)
    (hA2 : ∀ o ∈ os, o = 0 ∨ ∃ rr, R.find? (o - 1) = some rr ∧ ∀ r ∈ fpf', Disj rr r) :
    ∀ b o, v = .ptr b o → g.heap b ∨ (g.live b ∧ ∀ r ∈ fpf', Disj r (g.rg hst b)) := by
  intro b o hv
  subst hv
  rcases h with h | ⟨hl, ⟨s, hs1, hs2⟩ | ⟨hp0, hd⟩⟩
  · exact Or.inl h
  · obtain ⟨rr0, hrr0, hsub⟩ := hs2
    rcases hA2 (s + 1) hs1 with h | ⟨rr, hrr, hdis⟩
    · cases h
    · simp only [Nat.add_sub_cancel] at hrr
      have hrr' : rr0 = rr := Option.some.inj (hrr0.symm.trans hrr)
      rw [← hrr'] at hdis
      exact Or.inr ⟨hl, fun r hr => ((hdis r hr).symm).of_sub hsub⟩
  · exact Or.inr ⟨hl, fun r hr => hd r (hfp r hr)⟩

/-- A call (`lower_structural`) against `ExecSp`: the machine calls the callee on the mapped
    arguments from the words `ws` of the reserve the callee's footprint misses; the callee's run
    is as `CallPSp` says, H's `call` rule runs the callee to an outcome the contract relates to
    it, and binds its results. -/
theorem inst_call_sp {P : HSection} {S : SecFacts} {Dr : Derived} {fns : Nat → Option Fn}
    {E : SpEnv} {fname : String} {F : Frame} {L L' : List Nat} {c : FCtx} {k : Nat} {s : HStmt}
    {mb mb' : Nat} {ms ms' : List Stmt} {callee? : Option Nat} {vm' : VM} {ds : List Nat}
    {gn : String} {args : List Operand}
    (hRs : ResOk S (E.Res fname) (E.Slots fname))
    (hFP : ∀ kg fg, fns kg = some fg → E.FP fg.f.name = fg.F.fpf)
    (hA : At S F c Dr k s callee? L L' ds) (hnd : (defsOf ms).Nodup)
    (hi : s.inst = .base (.call gn args))
    (h : stmt c true F.vm s mb ms callee? = some (vm', mb', ms', ds))
    (hfg : ∀ kg, callee? = some kg → ∃ fg, fns kg = some fg ∧ c.src.funcs[kg]? = some fg.f ∧
      fg.k = kg ∧ ¬ fg.exactFn ∧ (F.keeps.contains fg.f.name = true → fg.retsFresh) ∧
      (∀ (j : Nat) (a : Operand) (p : Nat × Ty), args[j]? = some a → fg.f.params[j]? = some p →
        (S.z = true → Dr.op k a = true → fg.F.D p.1 = true) ∧
        (origOf F.O a ≠ [] → 0 ∈ origOf fg.F.O (.var p.1))) ∧
      (∀ r ∈ fg.F.fpf, r ∈ F.fpf) ∧
      (∀ y, ((y ∈ L' ∧ y ∉ s.defs) ∨ Operand.var y ∈ args) → ∀ o ∈ origOf F.O (.var y),
        o = 0 ∨ ∃ rr, F.R.find? (o - 1) = some rr ∧ ∀ r ∈ fg.F.fpf, Disj rr r)) :
    ∃ ds' args', ms = ⟨ds', .call gn args'⟩ :: ms' ∧ mb' = mb ∧
      ∀ (inh : List Nat) (g : Ghost) (hst : H.State) (w : World) (envH : HEnv) (envM : Env)
        (vs : List Val) (ws : List Nat),
        Inv S hst w g → ProtOk S E F.fpf fname inh g hst → EnvRel S.z F g hst envH envM L →
        (args'.mapM (evalOperand envM)).exec E.I w = some (.ok (vs, w)) →
        (∀ x ∈ ws, (∃ r ∈ E.Res fname, r.1 ≤ x ∧ x + 32 ≤ r.2) ∨ x ∈ E.Slots fname) →
        (∀ x ∈ ws, ∀ r ∈ E.FP gn, r.2 ≤ x ∨ x + 32 ≤ r.1) →
        (∀ e, CallPSp P E S Dr fns (inh ++ ws) gn vs w (.error e) →
          CallOk P E.I S F g hst w envH s L' (.error e)) ∧
        (∀ vals w' env', CallPSp P E S Dr fns (inh ++ ws) gn vs w (.ok (vals, w')) →
          (bind envM ds' vals).exec E.I w' = some (.ok (env', w')) →
          CallOk P E.I S F g hst w envH s L' (.ok (env', w'))) := by
  obtain ⟨kg, callee, tas, args', ds', rfl, hcal, hname, htas, hc, hargs', hms, hlen, hty, rfl, hvmx,
    rfl, rfl⟩ := stmt_call hi h
  refine ⟨ds', args', hms, rfl, ?_⟩
  intro inh g hst w envH envM vs ws hI hP hE hvs hws hdis
  obtain ⟨fg, hfns, hfgf, hfk, hnex, hkeep, harg, hfp, hA2⟩ := hfg kg rfl
  rw [hfgf] at hcal
  obtain rfl : fg.f = callee := Option.some.inj hcal
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hl1, hl2⟩, hl3⟩, hl4⟩ := hc
  have hargs : s.inst.args = args := by simp [hi, HInst.args, HInst.skel, Inst.args]
  obtain ⟨vsH, mws, hvsH, hmws, hvl, hml, htl, hrel⟩ := call_args hE hA.decls
    (fun y hy => hA.uses y (by rw [hargs]; exact hy)) htas hargs'
  have hdnd : (ds'.map (·.1)).Nodup := by
    rw [hms] at hnd
    simp only [defsOf, List.flatMap_cons, List.map_append] at hnd
    exact (List.nodup_append.mp hnd).1
  -- The machine's arguments.
  have hvs' : vs = mws.map (Val.int 256 ·) := by
    rw [mapM_evalOperand hmws] at hvs
    simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hvs
    exact hvs.1.symm
  subst hvs'
  -- Each argument.
  have hper : ∀ (j : Nat) (v : H.Val), vsH[j]? = some v → ∃ (aj : Operand) (m : Nat) (tj : Ty),
      args[j]? = some aj ∧ mws[j]? = some m ∧ tas[j]? = some tj ∧ v.fits tj = true ∧
      VRel g S.z (F.dOp aj) v m ∧ ValOk hst v ∧ OrigOk g hst F.R F.fpf (origOf F.O aj) v := by
    intro j v hv
    obtain ⟨aj, haj⟩ := get_of_len hv hvl
    obtain ⟨m, hmj⟩ := get_of_len hv (hvl.trans (hml.symm))
    obtain ⟨tj, htj⟩ := get_of_len haj htl.symm
    obtain ⟨hf, hr, ho, hor⟩ := hrel j aj v m tj haj hv hmj htj
    exact ⟨aj, m, tj, haj, hmj, htj, hf, hr, ho, hor⟩
  have hArg : ArgRel S fg g hst vsH (mws.map (Val.int 256 ·)) := by
    refine ⟨by rw [hvl, ← htl, hl1], by rw [List.length_map, hml, ← htl, hl1],
      fun j p v a hp hv ha => ?_⟩
    rw [List.getElem?_map] at ha
    cases hmj : mws[j]? with
    | none => rw [hmj] at ha; cases ha
    | some m =>
      rw [hmj] at ha
      simp only [Option.map_some, Option.some.injEq] at ha
      subst ha
      obtain ⟨aj, m', tj, haj, hmj', htj, hf, hr, ho, hor⟩ := hper j v hv
      rw [hmj] at hmj'
      obtain rfl := Option.some.inj hmj'
      obtain ⟨hd, h0⟩ := harg j aj p haj hp
      have hsw : sameW tj p.2 = true := hl2 (tj, p) (mem_zip_of htj hp)
      refine ⟨m, rfl, fits_sameW (sameW_symm hsw) hf, ?_, ho, ?_⟩
      · cases v with
        | agg _ => agg_absurd
        | cref _ _ _ => agg_absurd
        | int => exact hr
        | ptr b o => exact ⟨hr.1, fun hz => hd hz (by rw [← hA.dOp aj]; exact hr.2 hz)⟩
      · refine origOk_arg hor h0 hfp fun o ho' => ?_
        cases aj with
        | var y => exact hA2 y (Or.inr (List.mem_of_getElem? haj)) o ho'
        | imm => simp [origOf] at ho'
  have hArgSp : ArgRelSp S fg g hst vsH (mws.map (Val.int 256 ·)) := by
    refine ⟨hArg, fun v hv b o hvbo => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨aj, m, tj, haj, -, -, -, -, -, hor⟩ := hper j v hj
    refine argDisj_of hor hfp (fun o' ho' => ?_) b o hvbo
    cases aj with
    | var y => exact hA2 y (Or.inr (List.mem_of_getElem? haj)) o' ho'
    | imm => simp [origOf] at ho'
  -- What the callee is given.
  have hInh : InhOk S E fg.F.fpf (inh ++ ws) g hst := by
    refine { inh_lo := ?_, inh_fp := ?_, inh_live := ?_, inh_res := ?_ }
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hP.inh_lo x hx
      · rcases hws x hx with ⟨r, hr, h1, h2⟩ | hx'
        · have := hRs.lo r hr
          refine Or.inl ⟨?_, fun hh => by have := this.2 hh; omega⟩
          rcases this.1 with h3 | ⟨h3, h4⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨h3, by omega⟩
        · exact Or.inr (hRs.slots x hx')
    · intro x hx r hr
      rcases List.mem_append.mp hx with hx | hx
      · exact hP.inh_fp x hx r (hfp r hr)
      · exact hdis x hx r (by rw [← hname, hFP kg fg hfns]; exact hr)
    · intro x hx b hb
      rcases List.mem_append.mp hx with hx | hx
      · exact hP.inh_live x hx b hb
      · rcases hws x hx with ⟨r, hr, h1, h2⟩ | hx'
        · exact (hP.res_live r hr b hb).of_word ⟨h1, h2⟩
        · exact hP.slot_live x hx' b hb
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hP.inh_res x hx
      · rcases hws x hx with hr | hx'
        · exact Or.inl ⟨fname, hr⟩
        · exact Or.inr ⟨fname, hx'⟩
  have hrun := fun r (hcall : CallPSp P E S Dr fns (inh ++ ws) gn (mws.map (Val.int 256 ·)) w r) =>
    hcall kg fg hfns hname vsH g hst hI hInh hArgSp fun hx => absurd hx hnex
  refine ⟨fun e hcall => ?_, fun vals w' env' hcall hb => ?_⟩
  · obtain ⟨fo, hex, hfr⟩ := hrun _ hcall
    rcases hfr with ⟨o, rfl, hx⟩ | ⟨_, _, _, _, _, heq, _⟩
    · exact Or.inl ⟨o, fun rest => ExecBody.callHalt hi hvsH hex, Excuses.of_error hx⟩
    · cases heq
  · obtain ⟨fo, hex, hfr⟩ := hrun _ hcall
    rcases hfr with ⟨o, rfl, hx⟩ | ⟨vals₁, w₁, valsH, hst', g', heq, rfl, hI', hle, hrr, hsh, hfw⟩
    · exact Or.inl ⟨o, fun rest => ExecBody.callHalt hi hvsH hex, Excuses.of_ok hx _⟩
    · simp only [Except.ok.injEq, Prod.mk.injEq] at heq
      obtain ⟨h5, h6⟩ := heq
      subst vals₁ w₁
      obtain ⟨hrv, hrf⟩ := hrr
      have hlv : valsH.length = vals.length := hrv.length_eq
      have hlr : valsH.length = fg.f.rets.length := hrf.length_eq
      have hbl : ds'.length = vals.length := by rw [hlen, hl3, ← hlr, hlv]
      simp only [Fe.Sonatina.bind, hbl, beq_self_eq_true, if_true, Fe.M.exec_pure,
        Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      have hfit : ∀ (i : Nat) (d : Nat × Ty) (v : H.Val), s.dsts[i]? = some d → valsH[i]? = some v →
          v.fits d.2 = true := by
        intro i d v hd hv
        obtain ⟨t, ht⟩ := get_of_len (l₂ := fg.f.rets) hd hl3
        have hsw := hl4 (d, t) (mem_zip_of hd ht)
        exact fits_sameW hsw (forall₂_get hrf hv ht)
      have hbv : bindVals P.module.structs envH s.dsts valsH = some ((s.dsts.zip valsH).foldl
          (fun env (q : (Nat × Ty) × H.Val) => env.insert q.1.1 q.2) envH) := by
        unfold bindVals
        rw [if_pos]
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
        refine ⟨by rw [hl3, hlr], fun q hq => ?_⟩
        obtain ⟨i, hqi⟩ := List.mem_iff_getElem?.mp hq
        rw [List.getElem?_zip_eq_some] at hqi
        exact H.Val.fitsIn_of_fits (hfit i q.1 q.2 hqi.1 hqi.2)
      have hdl : s.dsts.length = valsH.length := by rw [hl3, hlr]
      have hkp : ∀ callee args₂, s.inst = .base (.call callee args₂) →
          F.keeps.contains callee = true → fpWord w'.memory = fpWord w.memory := by
        intro callee args₂ hci hk
        rw [hi] at hci
        obtain ⟨rfl, -⟩ : gn = callee ∧ args = args₂ := by simpa using hci
        exact hfw (hkeep (by rw [hname]; exact hk))
      refine Or.inr ⟨_, w', rfl, _, hst', g', hI', ?_, hle.mono_fp hfp,
        fun rest o hr => ExecBody.call hi hvsH hex hbv hr, hsh, hkp⟩
      have hdefs : s.defs = s.dsts.map (·.1) := rfl
      refine envRel_step' hE (fun y hy hn => hA.keep y hy (by rw [hdefs]; exact hn)) hbv ?_
        (fun y hy hn => hA.clob y (Or.inr hy) (by rw [hdefs]; exact hn)) ?_ ?_
      · intro r hr
        refine foldl_insert_away (fun q : (Nat × Ty) × Val => q.1.1) (fun q => q.2.as q.1.2) _ _
          fun q hq e => hr ?_
        rw [← e]
        exact List.mem_map_of_mem (List.of_mem_zip hq).1
      · intro y hy hn v m hv hvr hvo hor
        exact ⟨vrel_after hle hvr hvo, valOk_after hle hvo,
          origOk_after hor hvo hle hfp (hA2 y (Or.inl ⟨hy, by rw [hdefs]; exact hn⟩))⟩
      · intro x hx _
        obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hx
        obtain ⟨i, hdi⟩ := List.mem_iff_getElem?.mp hdm
        obtain ⟨v, hvi⟩ := get_of_len hdi hdl
        obtain ⟨mv, hmvi⟩ := get_of_len hvi hlv
        obtain ⟨q, hqi⟩ := get_of_len hdi hlen.symm
        obtain ⟨m, rfl, hvr, hvo, hheap⟩ := forall₂_get hrv hvi hmvi
        have hdt : F.decls.find? d.1 = some d.2 := hA.dsts d hdm
        have hfv := hfit i d v hdi hvi
        have hval : Ty.value d.2 = true := by
          obtain ⟨t, ht⟩ := get_of_len (l₂ := fg.f.rets) hdi hl3
          have := hl4 (d, t) (mem_zip_of hdi ht)
          simp only [sameW, Bool.and_eq_true] at this
          exact this.1.1
        have hmW : m < W := vrel_lt hvr hfv hval
        have hx' : F.vm.find? d.1 = some (.var q.1) :=
          hvmx (d, q.1) (mem_zip_of hdi (by rw [List.getElem?_map, hqi]; rfl))
        refine ⟨v, m, ?_, ⟨d.2, hdt, hfv⟩, ?_, ?_, hvo, ?_⟩
        · have := foldl_insert_get (fun q : (Nat × Ty) × H.Val => q.1.1) (fun q => q.2)
            (s.dsts.zip valsH) envH (by rw [map_fst_zip_key (·.1) _ _ hdl]; exact hA.nodup) (d, v)
            (mem_zip_of hdi hvi)
          exact this
        · rw [hx']
          simp only [Option.bind_some, mval]
          have := foldl_insert_get (fun q : (Nat × Ty) × Val => q.1.1) (fun q => q.2.as q.1.2)
            (ds'.zip vals) envM (by rw [map_fst_zip_key (·.1) _ _ hbl]; exact hdnd) (q, .int 256 m)
            (mem_zip_of hqi hmvi)
          simp only at this
          rw [this, hty q (List.mem_of_getElem? hqi)]
          simp only [W] at hmW
          simpa [Val.as, Ty.bits] using hmW
        · cases v with
          | agg _ => agg_absurd
          | cref _ _ _ => agg_absurd
          | int => exact hvr
          | ptr b o =>
            refine ⟨hvr.1, fun hz => ?_⟩
            have hs : stmtDerived Dr k s (some kg) = true := by
              simp only [stmtDerived, hi, Option.any_some]
              have := hvr.2 hz
              simpa [Fn.dret, hfk] using this
            rw [hA.D]
            exact hA.der hz hs d.1 (by rw [hdefs]; exact hx)
        · cases v with
          | agg _ => agg_absurd
          | cref _ _ _ => agg_absurd
          | int => trivial
          | ptr b o => exact Or.inl (hheap b o rfl)

end Fe.Sonatina.Stage3.Place
