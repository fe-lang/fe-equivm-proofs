import Fe.Sonatina.Stage3.Place.Fix
import Fe.Sonatina.Stage3.Place.SpillStatic
import Fe.Sonatina.Stage3.Place.InstEvmCalls
import Fe.Sonatina.Stage3.Place.Bytes
import Fe.Sonatina.Stage3.Place.Clamp
import Fe.Sonatina.Stage3.Place.Term

/-!
# Every statement is one of the four kinds (`StmtOblSp`)

`FnUnp.stmtOblSp`: at every statement the checking walk reaches, the pattern `stmt` matched gives
its obligation: a plain template (`StdKSp`) by its pattern lemma and its shape, a diamond (`DiaKSp`:
the dynamic `evm_mload_bytes`, the heap base clamp), a call (`CallKSp`), or a terminal fixed buffer
(`FixKSp`, rule S6), whose obligation is `Fix.lean`'s.
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

section disp

variable {src : HSection} {low : Module} {r : Record} {fn : Fn} {fr : FuncRec} {fl : FuncLower}
  {e : HBlock} {me : Block} {be : Nat} {rs : List (Nat × Nat × List (List Nat) × List Nat)}

theorem stdKsp_of {P : HSection} {S : SecFacts} {E : SpEnv} {fn : Fn} {b : HBlock} {i : Nat}
    {s : HStmt} {mb mb' : Nat} {ms ms' : List Stmt}
    (hnc : ∀ callee args, s.inst ≠ .base (.call callee args))
    (hbh : fn.F.bumpsStmt s = true → S.hasHeap = true)
    (hsh : ∃ pre, ms = pre ++ ms' ∧ TemplShape S.hasHeap E.c E.I pre)
    (h : ∀ g hst w envH envM, Inv S hst w g → EnvRel S.z fn.F g hst envH envM (fn.live b i) →
      (fn.exactFn → fn.fp b i = true → fpWord w.memory = S.e) →
      ∃ pre, ms = pre ++ ms' ∧ mb' = mb ∧
        TemplOk P E.I E.c S fn.F g hst w envH envM s (fn.live b (i + 1)) pre) :
    StdKSp P S E fn b i s mb ms mb' ms' := by
  refine ⟨hnc, hbh, fun g hst w envH envM hI hE hfr => ?_⟩
  obtain ⟨pre, h1, h2, h3⟩ := h g hst w envH envM hI hE hfr
  obtain ⟨ps, hps, hshape⟩ := hsh
  obtain rfl : ps = pre := List.append_cancel_right (hps.symm.trans h1)
  exact ⟨ps, h1, h2, hshape, h3⟩

theorem diaKsp_of {P : HSection} {S : SecFacts} {E : SpEnv} {fn : Fn} {b : HBlock} {i : Nat}
    {s : HStmt} {mb mb' : Nat} {ms ms' : List Stmt}
    (hnc : ∀ callee args, s.inst ≠ .base (.call callee args))
    (hbh : fn.F.bumpsStmt s = true → S.hasHeap = true)
    (hD : DiaOk P E.I E.c S fn.F fn.c s mb ms mb' ms' (fn.live b i) (fn.live b (i + 1)))
    (hsh : ∀ mblk cv t₁ t₂ jb pre₂, fn.c.mf.block? mb = some mblk → mblk.term = .br cv t₁ t₂ →
      fn.c.mf.block? mb' = some jb → jb.body = pre₂ ++ ms' →
      DiaShape S.hasHeap E.c E.I fn.c.mf ms t₁ t₂ mb' pre₂) :
    DiaKSp P S E fn b i s mb ms mb' ms' := by
  obtain ⟨mblk, cv, t₁, t₂, jb, pre₂, h1, h2, h3, h4, h5, h6⟩ := hD
  exact ⟨hnc, hbh, mblk, cv, t₁, t₂, jb, pre₂, h1, h2, h3, h4, h5,
    hsh mblk cv t₁ t₂ jb pre₂ h1 h2 h3 h4,
    fun g hst w envH envM hI hE r hr => h6 Ostuck g hst w envH envM hI hE r hr⟩

theorem ncall {s : HStmt} {x : HInst} (hi : s.inst = x) (hx : ∀ g a, x ≠ .base (.call g a)) :
    ∀ g a, s.inst ≠ .base (.call g a) := fun g a e => hx g a (hi ▸ e)

/-- Every statement the walk reaches is one of the four kinds, in the shape the simulation
    against `ExecSp` takes. -/
theorem FnUnp.stmtOblSp {efp : Option Nat} (U : FnUnp src low r fn fr fl e me be rs)
    (hc : check src low efp r = true) {E : SpEnv} (hcd : E.I.calldata.size < W)
    (hcM : E.c.symbol = fun s => src.symbols.lookup s)
    (hRs : ResOk (secS src r efp) (E.Res fn.c.mf.name) (E.Slots fn.c.mf.name))
    (hrc : ∀ b ∈ fn.f.blocks, ∀ o l, b.term = .returnCode o l → ∀ n, E.Res n = [] ∧ E.Slots n = [])
    (hstores : StoresOk E fn)
    (hRt : ∀ rg ∈ E.Res fn.c.mf.name, ∀ t ∈ termRanges fr fn.f, Disj rg t)
    (hSt : ∀ x ∈ E.Slots fn.c.mf.name, ∀ t ∈ termRanges fr fn.f, Disj (x, x + 32) t)
    (hFP : ∀ kg fg, mkFn src low r kg = some fg → E.FP fg.f.name = fg.F.fpf) :
    StmtOblSp src (secS src r efp) (secX src r).derived FixInv E (mkFn src low r) fn := by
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
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_bin hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_bin hI hE hA hi hd hst)
  next op a b' x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_cmp hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_cmp hI hE hA hi hd hst)
  next a x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_isZero hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_isZero hI hE hA hi hd hst)
  next a x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_not hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_unary (mk := Inst.not) (Or.inl rfl) hI hE hA hi hd hst)
  next a x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_neg hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_unary (mk := Inst.neg) (Or.inr (Or.inl rfl)) hI hE hA hi hd hst)
  next a x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_clz hi hd hst)
      fun _ _ _ _ _ hI hE _ =>
        inst_unary (mk := Inst.clz) (Or.inr (Or.inr rfl)) hI hE hA hi hd hst)
  next => simp at h0
  next op a b' x tx y ty hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_ovf hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_ovf hI hE hA hnd hi hd hst)
  next op a b' t x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_sat hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_sat hI hE hA hi hd hst)
  next op a t x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_cast hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_cast hI hE hA hi hd hst)
  next a x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_blackBox hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_blackBox hI hE hA hi hd hst)
  next sym x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_symAddr hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_symAddr U.cSym hcM hI hE hA hi hd hst)
  next sym x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_symSize hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_symSize U.cSym hcM hI hE hA hi hd hst)
  next dsts op args hi =>
    cases hfree : op.memFree
    · exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_evm hi hst)
        fun _ _ _ _ _ hI hE _ => inst_evmMem hfree hI hE hA hi hst)
    · exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_evm hi hst)
        fun _ _ _ _ _ hI hE _ => inst_evmFree hfree hI hE hA hi hst)
  next a t x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_mload hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_mload hI hE hA hi hd hst)
  next a v t hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_mstore hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_mstore hI hE hA hi hd hst)
  next d l hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_memzero hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_memzero hcd hI hE hA hi hd hst)
  next a l x tx hi hd =>
    cases l with
    | imm bits n =>
      exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
        (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_bytesImm hi hd hst)
        fun _ _ _ _ _ hI hE _ => inst_bytesImm hI hE hA hi hd hst)
    | var y =>
      obtain ⟨-, -, -, a', l', cur, ld, jn, lb, w, t1, t2, sh, jb, φ, -, -, hms0, hcur, hterm, hld,
        hlb, hph, hlt, hjb, hjbp, hφt, hinc, hx, hvm, hmb, hms', hds⟩ := stmt_bytesDyn hi hd hst
      subst hms0 hmb hms'
      exact Or.inr (Or.inl (diaKsp_of (ncall hi fun _ _ e => by cases e)
        (fun h => by simp [Frame.bumpsStmt, hi] at h)
        (inst_bytesDyn hA hmd hi hd hst) (dynShape hcur hterm hld hlb hjb)))
  next a t x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_truncNuw hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_truncNuw hI hE hA hi hd hst)
  next bt base idxs x tx hi hd =>
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_gep hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_gep (by rw [U.cSrc]) hI hE hA hnd hi hd hst)
  next t x tx hi hd =>
    obtain ⟨hRx, hsec, hA1⟩ := U.allocaFacts hS hb hs hp hi hd
    exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
      (fun h => by simp [Frame.bumpsStmt, hi] at h) (shape_alloca hi hd hst)
      fun _ _ _ _ _ hI hE _ => inst_alloca (by rw [U.cSrc]) hRx hsec hA1 hI hE hA hi hd hst)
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
      exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
        (fun _ => hheap) (shape_trans hi hd hl hst hheap)
        fun _ _ _ _ _ hI hE _ => by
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
        exact Or.inr (Or.inl (diaKsp_of (ncall hi fun _ _ e => by cases e) (fun _ => hheap)
          (inst_clamp hheap hF0 hmin hfpH hA1 hA hmd hnd hi hd hwx hta hbump hms hcl hsz hms2 hms3 hx
            rfl hds)
          (clampShape hms hcl hsz hms2 hms3 hheap)))
      · have hbump : fn.F.bumps x = true ∧ (secS src r efp).nobump = false :=
          ⟨by rw [U.bumpsEq]; simp [FuncRec.bumps, hl], U.nobump_false hl⟩
        have hds' : ds.Nodup := by
          obtain ⟨pre2, hpre2, hdsz⟩ := mallocSize_defs hsz
          have : defsOf ms = ds ++ defsOf ms' := by
            rw [hms, hpre2, hms2, hms3, hds, hdsz]
            simp [defsOf, List.flatMap_append]
          rw [this] at hnd
          exact (List.nodup_append.mp hnd).1
        exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
          (fun _ => hheap) (shape_heap hms hsz hms2 hms3 hheap)
          fun _ _ _ _ _ hI hE _ => by
            obtain ⟨pre, h1, h2⟩ := inst_heap hheap hF0 hfpH hA1 hI hE hA hds' hi hd hwx hta hbump hms
              hsz hms2 hms3 hx hds
            exact ⟨pre, h1, hmb, h2⟩)
    · -- an exact-base transient block
      obtain ⟨hheap, hF0, -⟩ := U.heapFacts hS hb hsm hd hl
      obtain ⟨hRx, hfpH, hA1⟩ := U.mallocFacts hS hb hs hp hi hd hl
      obtain ⟨hwx, hta, -, rfl, hx, hmb, hds⟩ := stmt_exactT hi hd hl hst
      obtain ⟨hex, hfp, hbase⟩ := U.exactSite hS hb hs hi hd hl
      rw [hbase] at hx
      have hT : fn.c.frec.isTransient x = true := by
        unfold FuncRec.isTransient
        exact List.any_eq_true.mpr ⟨(x, .heap minBase (some eb) false), lookup_mem hl, by simp⟩
      exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
        (fun _ => hheap) ⟨[], rfl, shape_low (fun _ h => nomatch h)⟩
        fun _ _ _ _ _ hI hE hfr => by
          obtain ⟨pre, h1, h2⟩ := inst_exactT hheap hF0 hRx hfpH hA1 hI hE hA hi hd hwx hta hT
            (hfr hex hfp) rfl hx hds
          exact ⟨pre, h1, hmb, h2⟩)
    · -- an exact-base bump
      obtain ⟨hheap, hF0, -⟩ := U.heapFacts hS hb hsm hd hl
      obtain ⟨-, hfpH, hA1⟩ := U.mallocFacts hS hb hs hp hi hd hl
      obtain ⟨hwx, hta, -, szo, ms2, dsz, nf, ms3, hsz, hms2, hms3, hx, hmb, hds⟩ :=
        stmt_exactB hi hd hl hst
      have hsh := shape_exactB (hh := (secS src r efp).hasHeap) (cM := E.c) (I := E.I) hsz hms2 hms3
        hheap
      obtain ⟨hex, hfp, hbase⟩ := U.exactSite hS hb hs hi hd hl
      rw [hbase] at hx hms2
      have hbump : fn.F.bumps x = true ∧ (secS src r efp).nobump = false :=
        ⟨by rw [U.bumpsEq]; simp [FuncRec.bumps, hl], U.nobump_false hl⟩
      have heF0 : (secS src r efp).e ≤ (secS src r efp).F0 := foldl_max_ge_init _ _
      exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e)
        (fun _ => hheap) hsh fun _ _ _ _ _ hI hE hfr => by
        obtain ⟨pre, h1, h2⟩ := inst_exactB hheap hF0 heF0 hfpH hA1 hI hE hA hi hd hwx hta hbump
          (hfr hex hfp) hsz hms2 hms3 hx hds
        exact ⟨pre, h1, hmb, h2⟩)
    · have hlr : fr.mallocs.lookup x = some (.fixed base rule) := by rw [← U.frec]; exact hl
      by_cases hterm : rule = .terminal
      · subst hterm
        have ht := mem_termRanges hb hsm hi hd hlr
        exact Or.inr (Or.inr (Or.inr (U.fixOblSp hS hcM hRs hrc hstores hb hs hp hi hd hlr
          (fun rg hrg => hRt rg hrg _ ht) (fun x hx => hSt x hx _ ht)
          (by rw [U.hfpf]; exact (fpOk_get hS.fp U.memP).2.2.2.2.2.1 _ ht) hst)))
      · obtain ⟨rg, hR, hrg1, himm, hvar, hb32, -, hz, hh, hfp, hA1⟩ :=
          U.fixedFacts hS hb hs hp hi hd hl hterm
        obtain ⟨hwx, hta, hx, hmb, hms', hds⟩ := stmt_fixed hi hd hl hst
        have hFx : fn.c.frec.isFixed x = true := by
          unfold FuncRec.isFixed
          exact List.any_eq_true.mpr ⟨(x, .fixed base rule), lookup_mem hl, by simp⟩
        exact Or.inl (stdKsp_of (ncall hi fun _ _ e => by cases e) (fun h => by
            simp [Frame.bumpsStmt, hi, hd, U.bumpsEq, FuncRec.bumps, hl] at h)
          ⟨[], by rw [hms']; rfl, shape_low (fun _ h => nomatch h)⟩ fun _ _ _ _ _ hI hE _ => by
            obtain ⟨pre, h1, h2⟩ := inst_fixed hI hE hA hi hd hwx hta hFx hR hrg1 himm hvar hb32
              hz hh hfp hA1 hms'.symm hx hds
            exact ⟨pre, h1, hmb, h2⟩)
  next dsts gn args hi =>
    obtain ⟨ds', args', hms, hmb, hcall⟩ := inst_call_sp (fns := mkFn src low r) (E := E)
      (fname := fn.c.mf.name) hRs hFP hA hnd hi hst (U.callFacts hc hb hs hp hi)
    exact Or.inr (Or.inr (Or.inl ⟨gn, args, ds', args', hi, hms, hmb, hcall⟩))
  next => simp at h0

end disp

end Fe.Sonatina.Stage3.Place
