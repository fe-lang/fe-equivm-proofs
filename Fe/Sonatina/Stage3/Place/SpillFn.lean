import Fe.Sonatina.Stage3.Place.SpillStatic

/-!
# S-3 for one section (`place_lower_sound_spills`)

The obligations of a function of a checked section with a spill reserve (`fnOkSp_of`), and the
statement: every `ExecSp` run of the section's entry function from the entry free-pointer store
is matched by a run of H.
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

section fn

/-- The run of a lowered section from its entry as `ExecSp` runs it: the entry free pointer stored
    at `0x40`, then the entry function with nothing protected.  The entry never returns, so the
    run ends in an exit. -/
def ExecSpRun (E : SpEnv) (efp : Option Nat) (entry : String) (w : World)
    (r : Except (Exit World) (ByteArray × World)) : Prop :=
  ∃ w₁, (match efp with
      | some ptr => mstore (UInt256.ofNat 0x40) (UInt256.ofNat ptr)
      | none => pure () : FeM Unit).exec E.I w = some (.ok ((), w₁)) ∧
    ∃ e, r = .error e ∧ ExecSp E [] entry [] w₁ (.error e)


variable {src : HSection} {low : Module} {r : Record} {fn : Fn} {fr : FuncRec} {fl : FuncLower}
  {e : HBlock} {me : Block} {be : Nat} {rs : List (Nat × Nat × List (List Nat) × List Nat)}

/-- What follows a block's statements: nothing, or the stores of `evm_revert_word` and its
    revert (no `evm_return_code` in a section with a reserve). -/
theorem FnUnp.tshape (U : FnUnp src low r fn fr fl e me be rs)
    (hnoret : ∀ b ∈ fn.f.blocks, ∀ o l, b.term ≠ .returnCode o l) :
    ∀ b ∈ fn.f.blocks, ∀ mb ms cs, fn.pos b b.body.length = some (mb, ms, cs) →
      ∀ mblk, fn.c.mf.block? mb = some mblk →
        ms = [] ∨ ((∀ s ∈ ms, LowStmt s) ∧ LowTerm mblk.term) := by
  intro b hb mb ms cs hp mblk hmblk
  obtain ⟨mb₀, mblk₀, tbk, ms₀, cs₀, dss, tblk, -, hpos, htb, -, htblk, hto, -⟩ := U.walkOk hb
  rw [hpos] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  subst tbk ms₀ cs₀
  rw [htblk] at hmblk
  obtain rfl := Option.some.inj hmblk
  cases ht : b.term with
  | base t =>
    rw [ht] at hto
    simp only [termOk, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hto
    exact Or.inl hto.1
  | returnCode o l => exact absurd ht (hnoret b hb o l)
  | revertWord s wd =>
    rw [ht] at hto
    have hto' : revertWordOk fn.c fn.F.vm s wd ms tblk.term = true := hto
    obtain ⟨w', hw', hmt, -, -, hsel⟩ := revertWordOk_some hto'
    refine Or.inr ⟨?_, Or.inl hmt⟩
    rcases hsel with ⟨b', v, rfl, rfl⟩ | ⟨x, s', t, rfl, hs', hne, rfl⟩
    · intro st hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · exact LowStmt.store (a := 0) (by norm_num)
      · exact LowStmt.store (a := 4) (by norm_num)
    · intro st hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl
      · exact LowStmt.ro (LowRO.pure rfl)
      · exact LowStmt.store (a := 0) (by norm_num)
      · exact LowStmt.store (a := 4) (by norm_num)
  | returnWord wd =>
    rw [ht] at hto
    have hto' : wordTermOk fn.c fn.F.vm wd ms tblk.term returnWordTerm = true := hto
    obtain ⟨w', hw', hmt, -, hms⟩ := wordTermOk_some hto'
    subst hms
    refine Or.inr ⟨?_, Or.inr (Or.inl hmt)⟩
    intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst
    exact LowStmt.store (a := 0) (by norm_num)
  | revertBareWord wd =>
    rw [ht] at hto
    have hto' : wordTermOk fn.c fn.F.vm wd ms tblk.term revertBareWordTerm = true := hto
    obtain ⟨w', hw', hmt, -, hms⟩ := wordTermOk_some hto'
    subst hms
    refine Or.inr ⟨?_, Or.inr (Or.inr hmt)⟩
    intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst
    exact LowStmt.store (a := 0) (by norm_num)

/-- The footprint table at the name of a function of the section is the function's. -/
theorem mkFn_fp {src : HSection} {low : Module} {r : Record} {efp : Option Nat} {k : Nat}
    {fg : Fn} (hc : check src low efp r = true) (hk : mkFn src low r k = some fg) :
    (fpTable src r).get fg.f.name = fg.F.fpf := by
  obtain ⟨-, fr, fl, e, me, be, rs, U⟩ := fn_unp hc hk
  exact fpTable_get U

/-- Every function of a section the check accepts, with a spill reserve, satisfies the obligations
    of the simulation against `ExecSp`. -/
theorem fnOkSp_of {src : HSection} {low : Module} {r : Record} {efp : Option Nat} {k : Nat}
    {fn : Fn} (hc : check src low efp r = true) (hk : mkFn src low r k = some fn) {E : SpEnv}
    (hcd : E.I.calldata.size < W) (hcM : E.c.symbol = fun s => src.symbols.lookup s)
    (hRes : E.Res = (resTable src r).get) (hFP : E.FP = (fpTable src r).get)
    (hsp : ∃ kf ∈ secP src r, ¬ kf.2.2.reserves.isEmpty) :
    FnOkSp src (secS src r efp) (secX src r).derived FixInv low E (mkFn src low r) fn := by
  have hS := check_facts hc
  obtain ⟨-, fr, fl, e, me, be, rs, U⟩ := fn_unp hc hk
  obtain ⟨hnofix, hnoex, hnoret, hres⟩ := s9_facts hS.s9 hsp
  have hname : fn.c.mf.name = fn.f.name := Module.func_name (U.hname hS.hints)
  have hrs : E.Res fn.c.mf.name = reserveRanges r fr := by rw [hname, hRes]; exact resTable_get U
  have hX := fixObls_of hc hk E.I hcM
  have hfr : fn.c.frec = fr := U.frec
  have hmf : ∀ b ∈ fn.f.blocks, ∀ o l, b.term ≠ .returnCode o l :=
    fun b hb o l => hnoret _ U.memP b hb o l
  have hRs : ResOk (secS src r efp) (E.Res fn.c.mf.name) := by
    rw [hrs]
    intro rg hrg
    obtain ⟨h60, hh, -⟩ := hres _ U.memP rg hrg
    exact ⟨h60, hh⟩
  have hnf : ∀ s, fr.isFixedBlock s = false := by
    intro s
    unfold FuncRec.isFixedBlock
    cases hl : fr.mallocs.lookup s with
    | none => rfl
    | some m =>
      cases m with
      | heap _ _ _ => rfl
      | fixed b ru => exact absurd rfl (hnofix _ U.memP s _ (lookup_mem hl) b ru)
  have hfpR : ∀ x ∈ ownRanges ((secX src r).rangesAt fn.k) fn.f ++
      heapRanges fr ((secX src r).rangesAt fn.k) fn.f, x ∈ fn.F.fpf := by
    intro x hx
    rw [U.hfpf]
    obtain ⟨h1, h2, -⟩ := fpOk_get hS.fp U.memP
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx
  refine ⟨U.hname hS.hints, U.hsrc, fun b hb => U.blk hb, fun b hb => U.walks hb, U.entryObl E.I,
    U.phiObl hS E.I, ?_, U.termObl hS E.I E.c, U.tshape hmf, hX.qEntry, hX.qStep, hX.qEdge, hRs,
    ?_, ?_, ?_⟩
  · refine U.stmtOblSp hc hcd hcM hRs ?_ ?_ ?_
    · intro kg fg hkg
      rw [hFP]
      exact mkFn_fp hc hkg
    · intro x base rule hl
      rw [hfr] at hl
      exact hnofix _ U.memP x _ (lookup_mem hl) base rule rfl
    · intro x mb eb u hl
      rw [hfr] at hl
      exact hnoex _ U.memP x _ (lookup_mem hl) mb eb u rfl
  · intro rg hrg
    rw [hrs] at hrg
    rw [U.hfpf]
    exact (fpOk_get hS.fp U.memP).2.2.1 rg hrg
  · intro s rr hf
    rw [U.hR] at hf
    have hsite := rangesOf_sites (by rwa [rangesAt_eq U.memP] at hf)
    have hmem := mem_ownHeap hnf hsite hf
    refine ⟨hfpR _ hmem, fun rg hrg => ?_⟩
    rw [hrs] at hrg
    exact (disjoint_iff _ _).mp (List.all_eq_true.mp (hres _ U.memP rg hrg).2.2 rr hmem)
  · rcases U.freshCases with hem | hany
    · exact hem
    · exfalso
      obtain ⟨⟨k', f', fr'⟩, hm, hex⟩ := List.any_eq_true.mp hany
      exact hasExact_false (fun x m hxm b eb u => hnoex _ hm x m hxm b eb u) hex

/-- The memory after the entry free-pointer store. -/
def entryMem (efp : Option Nat) (m : ByteArray) : ByteArray :=
  match efp with
  | some ep => (UInt256.ofNat ep).toByteArray.write 0 m 64 32
  | none => m

/-- The entry free-pointer store changes the memory only, at `0x40`. -/
theorem entry_store_world {efp : Option Nat} {I : ExecutionEnv} {w w₁ : World}
    (h : (match efp with
      | some ptr => mstore (UInt256.ofNat 0x40) (UInt256.ofNat ptr)
      | none => pure () : FeM Unit).exec I w = some (.ok ((), w₁))) :
    w₁ = { w with memory := entryMem efp w.memory } := by
  cases efp with
  | none =>
    have h0 : (pure () : FeM Unit).exec I w = some (.ok ((), w)) := rfl
    simp only [h0, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    rfl
  | some ep =>
    rw [exec_mstore64 I w ep] at h
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, true_and] at h
    subst h
    rfl

/-- S-3 for one section: every `ExecSp` run of the lowered section from the entry free-pointer
    store, in a section with a spill reserve, is matched by a run of H of the section on the same
    call and feed. -/
theorem place_lower_sound_spills {src : HSection} {low : Module} {efp : Option Nat} {rec : Record}
    {symbols : List (String × Nat × Nat)} {entry : String}
    (hc : check src low efp rec = true) (hsp : ∃ kf ∈ secP src rec, ¬ kf.2.2.reserves.isEmpty)
    (hsym : symbols = src.symbols) (hentry : entry = src.entry) :
    ∀ I σ A feed r, I.calldata.size < 2 ^ 256 →
      ExecSpRun ⟨low, ⟨(symbols.lookup ·), low.fixedEnd, low.structs⟩, I,
        (resTable src rec).get, (fpTable src rec).get⟩ efp entry (World.init σ A feed) r →
      ∃ out, ExecFunc src I src.entry [] (State.init (World.init σ A feed)) (.halt out) ∧
        Matches out r := by
  intro I σ A feed r hcd h
  have hS := check_facts hc
  set E : SpEnv := ⟨low, ⟨(symbols.lookup ·), low.fixedEnd, low.structs⟩, I,
    (resTable src rec).get, (fpTable src rec).get⟩ with hE
  have hcM : E.c.symbol = fun s => src.symbols.lookup s := by rw [hE]; subst hsym; rfl
  obtain ⟨kE, e₀, hkE, he₀, hpar⟩ := hS.entry
  obtain ⟨hname, hfirst⟩ := firstOf_of_findIdx hkE he₀
  obtain ⟨fnE, hmk, hfE⟩ := mkFn_some hc he₀ hfirst
  have hall : ∀ kg fg, mkFn src low rec kg = some fg →
      FnOkSp src (secS src rec efp) (secX src rec).derived FixInv low E (mkFn src low rec) fg :=
    fun kg fg hk => fnOkSp_of hc hk hcd hcM rfl rfl hsp
  have hFP : ∀ kg fg, mkFn src low rec kg = some fg → E.FP fg.f.name = fg.F.fpf :=
    fun kg fg hk => mkFn_fp hc hk
  obtain ⟨w₁, hpre, e, rfl, hrun⟩ := h
  have hw₁ := entry_store_world hpre
  have hinv : Inv (secS src rec efp) (State.init (World.init σ A feed)) w₁
      ⟨fun _ => 0, fun _ => False, fun _ => False⟩ := by
    rw [hw₁]
    refine inv_init hS _ _ (fun e he => ?_)
    have hep : e < 2 ^ 32 := hS.s45'.2.1 e he
    subst he
    simp only [entryMem]
    rw [fpWord_mstore, Nat.mod_eq_of_lt (lt_of_lt_of_le hep (by unfold W; norm_num))]
  have hArg : ArgRelSp (secS src rec efp) fnE ⟨fun _ => 0, fun _ => False, fun _ => False⟩
      (State.init (World.init σ A feed)) [] [] := by
    refine ⟨⟨by rw [hfE, hpar]; rfl, by rw [hfE, hpar]; rfl, fun j p v a hp _ _ => ?_⟩,
      fun v hv => absurd hv List.not_mem_nil⟩
    rw [hfE, hpar] at hp; cases hp
  have hen : fnE.f.name = entry := by rw [hfE, hname, hentry]
  obtain ⟨fo, hex, hfr⟩ := callPSp_execSp (E := E) rfl hall hFP hrun kE fnE hmk hen [] _ _ hinv
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩ hArg
  rw [hentry] at hex
  rcases hfr with ⟨o, rfl, hx⟩ | ⟨_, _, _, _, _, heq, _⟩
  · refine ⟨o, hex, ?_⟩
    rcases hx with hx | hx | ⟨e', he', hm⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · cases he'; exact hm
  · cases heq

end fn

end Fe.Sonatina.Stage3.Place
