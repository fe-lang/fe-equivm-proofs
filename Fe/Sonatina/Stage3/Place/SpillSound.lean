import Fe.Sonatina.Stage3.Place.Sound
import Fe.Sonatina.Stage3.Place.SpillShape

/-!
# S-3: Slice 1 against `ExecSp` for one section

The obligations of every function of a checked section with a spill reserve (`FnOkSp`), from the
checks (`fnOkSp_of`), and the statement (`place_lower_sound_spills`): every `ExecSp` run of the
lowered section's entry function is matched by a run of H.  A section with a reserve has no fixed
buffer and no `evm_return_code` (rule S9), so the unspilled proof's terminal fixed buffers do not
arise.
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

section disp

variable {src : HSection} {low : Module} {r : Record} {fn : Fn} {fr : FuncRec} {fl : FuncLower}
  {e : HBlock} {me : Block} {be : Nat} {rs : List (Nat × Nat × List (List Nat) × List Nat)}

theorem stdKsp_of {P : HSection} {S : SecFacts} {E : SpEnv} {fn : Fn} {b : HBlock} {i : Nat}
    {s : HStmt} {mb mb' : Nat} {ms ms' : List Stmt}
    (hnc : ∀ callee args, s.inst ≠ .base (.call callee args))
    (hsh : ∃ pre, ms = pre ++ ms' ∧ TemplShape E.c E.I pre)
    (h : ∀ g hst w envH envM, Inv S hst w g → EnvRel S.z fn.F g hst envH envM (fn.live b i) →
      ∃ pre, ms = pre ++ ms' ∧ mb' = mb ∧
        TemplOk P E.I E.c S fn.F g hst w envH envM s (fn.live b (i + 1)) pre) :
    StdKSp P S E fn b i s mb ms mb' ms' := by
  refine ⟨hnc, fun g hst w envH envM hI hE => ?_⟩
  obtain ⟨pre, h1, h2, h3⟩ := h g hst w envH envM hI hE
  obtain ⟨ps, hps, hshape⟩ := hsh
  obtain rfl : ps = pre := List.append_cancel_right (hps.symm.trans h1)
  exact ⟨ps, h1, h2, hshape, h3⟩

theorem diaKsp_of {P : HSection} {S : SecFacts} {E : SpEnv} {fn : Fn} {b : HBlock} {i : Nat}
    {s : HStmt} {mb mb' : Nat} {ms ms' : List Stmt}
    (hnc : ∀ callee args, s.inst ≠ .base (.call callee args))
    (hD : DiaOk P E.I E.c S fn.F fn.c s mb ms mb' ms' (fn.live b i) (fn.live b (i + 1)))
    (hsh : ∀ mblk cv t₁ t₂ jb pre₂, fn.c.mf.block? mb = some mblk → mblk.term = .br cv t₁ t₂ →
      fn.c.mf.block? mb' = some jb → jb.body = pre₂ ++ ms' →
      DiaShape E.c E.I fn.c.mf ms t₁ t₂ mb' pre₂) :
    DiaKSp P S E fn b i s mb ms mb' ms' := by
  obtain ⟨mblk, cv, t₁, t₂, jb, pre₂, h1, h2, h3, h4, h5, h6⟩ := hD
  exact ⟨hnc, mblk, cv, t₁, t₂, jb, pre₂, h1, h2, h3, h4, h5,
    hsh mblk cv t₁ t₂ jb pre₂ h1 h2 h3 h4,
    fun g hst w envH envM hI hE r hr => h6 Ostuck g hst w envH envM hI hE r hr⟩

theorem ncall {s : HStmt} {x : HInst} (hi : s.inst = x) (hx : ∀ g a, x ≠ .base (.call g a)) :
    ∀ g a, s.inst ≠ .base (.call g a) := fun g a e => hx g a (hi ▸ e)

/-- Every statement the walk reaches is one of the three kinds, in the shape the simulation
    against `ExecSp` takes. -/
theorem FnUnp.stmtOblSp {efp : Option Nat} (U : FnUnp src low r fn fr fl e me be rs)
    (hc : check src low efp r = true) {E : SpEnv} (hcd : E.I.calldata.size < W)
    (hcM : E.c.symbol = fun s => src.symbols.lookup s)
    (hRs : ResOk (secS src r efp) (E.Res fn.c.mf.name))
    (hFP : ∀ kg fg, mkFn src low r kg = some fg → E.FP fg.f.name = fg.F.fpf)
    (hnofix : ∀ x base rule, fn.c.frec.mallocs.lookup x ≠ some (.fixed base rule))
    (hnoex : ∀ x mb eb u, fn.c.frec.mallocs.lookup x ≠ some (.heap mb (some eb) u)) :
    StmtOblSp src (secS src r efp) (secX src r).derived E (mkFn src low r) fn := by
  intro b hb i s hs mb ms cs hp vm' mb' ms' ds hst
  have hS := check_facts hc
  have hA := U.at hS hb hs hp hst
  have hnd := U.nodup hb hp
  have hmd : (mdefs fn.c.mf).Nodup := U.shape'.2.2.2.2.2.2.2.2.2.2.1
  have hsm : s ∈ b.body := List.mem_of_getElem? hs
  have h0 := hst
  unfold stmt at h0
  split at h0
  next op a b' x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_bin hi hd hst)
      fun _ _ _ _ _ hI hE => inst_bin hI hE hA hi hd hst)
  next op a b' x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_cmp hi hd hst)
      fun _ _ _ _ _ hI hE => inst_cmp hI hE hA hi hd hst)
  next a x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_isZero hi hd hst)
      fun _ _ _ _ _ hI hE => inst_isZero hI hE hA hi hd hst)
  next a x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_not hi hd hst)
      fun _ _ _ _ _ hI hE => inst_unary (mk := Inst.not) (Or.inl rfl) hI hE hA hi hd hst)
  next a x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_neg hi hd hst)
      fun _ _ _ _ _ hI hE => inst_unary (mk := Inst.neg) (Or.inr (Or.inl rfl)) hI hE hA hi hd hst)
  next a x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_clz hi hd hst)
      fun _ _ _ _ _ hI hE =>
        inst_unary (mk := Inst.clz) (Or.inr (Or.inr rfl)) hI hE hA hi hd hst)
  next => simp at h0
  next op a b' x tx y ty hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_ovf hi hd hst)
      fun _ _ _ _ _ hI hE => inst_ovf hI hE hA hnd hi hd hst)
  next op a b' t x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_sat hi hd hst)
      fun _ _ _ _ _ hI hE => inst_sat hI hE hA hi hd hst)
  next op a t x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_cast hi hd hst)
      fun _ _ _ _ _ hI hE => inst_cast hI hE hA hi hd hst)
  next a x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_blackBox hi hd hst)
      fun _ _ _ _ _ hI hE => inst_blackBox hI hE hA hi hd hst)
  next sym x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_symAddr hi hd hst)
      fun _ _ _ _ _ hI hE => inst_symAddr U.cSym hcM hI hE hA hi hd hst)
  next sym x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_symSize hi hd hst)
      fun _ _ _ _ _ hI hE => inst_symSize U.cSym hcM hI hE hA hi hd hst)
  next dsts op args hi =>
    cases hfree : op.memFree
    · exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_evm hi hst)
        fun _ _ _ _ _ hI hE => inst_evmMem hfree hI hE hA hi hst)
    · exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_evm hi hst)
        fun _ _ _ _ _ hI hE => inst_evmFree hfree hI hE hA hi hst)
  next a t x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_mload hi hd hst)
      fun _ _ _ _ _ hI hE => inst_mload hI hE hA hi hd hst)
  next a v t hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_mstore hi hd hst)
      fun _ _ _ _ _ hI hE => inst_mstore hI hE hA hi hd hst)
  next d l hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_memzero hi hd hst)
      fun _ _ _ _ _ hI hE => inst_memzero hcd hI hE hA hi hd hst)
  next a l x tx hi hd =>
    cases l with
    | imm bits n =>
      exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_bytesImm hi hd hst)
        fun _ _ _ _ _ hI hE => inst_bytesImm hI hE hA hi hd hst)
    | var y =>
      obtain ⟨-, -, -, a', l', cur, ld, jn, lb, w, t1, t2, sh, jb, φ, -, -, hms0, hcur, hterm, hld,
        hlb, hph, hlt, hjb, hjbp, hφt, hinc, hx, hvm, hmb, hms', hds⟩ := stmt_bytesDyn hi hd hst
      subst hms0 hmb hms'
      exact Or.inr (Or.inl (diaKsp_of (ncall hi fun _ _ e => by cases e)
        (inst_bytesDyn hA hmd hi hd hst) (dynShape hcur hterm hld hlb hjb)))
  next a t x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_truncNuw hi hd hst)
      fun _ _ _ _ _ hI hE => inst_truncNuw hI hE hA hi hd hst)
  next bt base idxs x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_gep hi hd hst)
      fun _ _ _ _ _ hI hE => inst_gep (by rw [U.cSrc]) hI hE hA hnd hi hd hst)
  next t x tx hi hd =>
    obtain ⟨hRx, hsec, hA1⟩ := U.allocaFacts hS hb hs hp hi hd
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_alloca hi hd hst)
      fun _ _ _ _ _ hI hE => inst_alloca (by rw [U.cSrc]) hRx hsec hA1 hI hE hA hi hd hst)
  next a x tx hi hd =>
    rcases hl : fn.c.frec.mallocs.lookup x with _ | m
    · simp [hl] at h0
    rcases m with ⟨minBase, _ | eb, _ | _⟩ | ⟨base, rule⟩
    · obtain ⟨hheap, hF0, -⟩ := U.heapFacts hS hb hsm hd hl
      obtain ⟨hRx, hfpH, hA1⟩ := U.mallocFacts hS hb hs hp hi hd hl
      obtain ⟨hwx, hta, -, b0, hms, hx, hmb, hds⟩ := stmt_trans hi hd hl hst
      have hT : fn.c.frec.isTransient x = true := by
        unfold FuncRec.isTransient
        exact List.any_eq_true.mpr ⟨(x, .heap minBase none false), lookup_mem hl, by simp⟩
      exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_trans hi hd hl hst)
        fun _ _ _ _ _ hI hE => by
          obtain ⟨pre, h1, h2⟩ := inst_trans hheap hF0 hRx hfpH hA1 hI hE hA hi hd hwx hta hT hms
            hx hds
          exact ⟨pre, h1, hmb, h2⟩)
    · obtain ⟨hheap, hF0, hmin⟩ := U.heapFacts hS hb hsm hd hl
      obtain ⟨-, hfpH, hA1⟩ := U.mallocFacts hS hb hs hp hi hd hl
      obtain ⟨hwx, hta, -, b0, rest1, base, mb1, ms1, dc, szo, ms2, dsz, nf, ms3, hms, hcl, hsz,
        hms2, hms3, hx, hmb, hds⟩ := stmt_heap hi hd hl hst
      rcases hcl with hcl | ⟨rfl, rfl, rfl, rfl⟩
      · subst hmb
        have hbump : fn.F.bumps x = true ∧ (secS src r efp).nobump = false :=
          ⟨by rw [U.bumpsEq]; simp [FuncRec.bumps, hl], U.nobump_false hl⟩
        exact Or.inr (Or.inl (diaKsp_of (ncall hi fun _ _ e => by cases e)
          (inst_clamp hheap hF0 hmin hfpH hA1 hA hmd hnd hi hd hwx hta hbump hms hcl hsz hms2 hms3 hx
            rfl hds)
          (clampShape hms hcl hsz hms2 hms3)))
      · have hbump : fn.F.bumps x = true ∧ (secS src r efp).nobump = false :=
          ⟨by rw [U.bumpsEq]; simp [FuncRec.bumps, hl], U.nobump_false hl⟩
        have hds' : ds.Nodup := by
          obtain ⟨pre2, hpre2, hdsz⟩ := mallocSize_defs hsz
          have : defsOf ms = ds ++ defsOf ms' := by
            rw [hms, hpre2, hms2, hms3, hds, hdsz]
            simp [defsOf, List.flatMap_append]
          rw [this] at hnd
          exact (List.nodup_append.mp hnd).1
        exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (shape_heap hms hsz hms2 hms3)
          fun _ _ _ _ _ hI hE => by
            obtain ⟨pre, h1, h2⟩ := inst_heap hheap hF0 hfpH hA1 hI hE hA hds' hi hd hwx hta hbump hms
              hsz hms2 hms3 hx hds
            exact ⟨pre, h1, hmb, h2⟩)
    · exact absurd hl (hnoex x minBase eb false)
    · exact absurd hl (hnoex x minBase eb true)
    · exact absurd hl (hnofix x base rule)
  next dsts gn args hi =>
    obtain ⟨ds', args', hms, hmb, hcall⟩ := inst_call_sp (fns := mkFn src low r) (E := E)
      (fname := fn.c.mf.name) hRs hFP hA hnd hi hst (U.callFacts hc hb hs hp hi)
    exact Or.inr (Or.inr ⟨gn, args, ds', args', hi, hms, hmb, hcall⟩)
  next => simp at h0

end disp

end Fe.Sonatina.Stage3.Place
