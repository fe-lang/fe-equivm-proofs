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

variable {src : HSection} {low : Module} {r : Record} {fn : Fn} {fr : FuncRec} {fl : FuncLower}
  {e : HBlock} {me : Block} {be : Nat} {rs : List (Nat × Nat × List (List Nat) × List Nat)}

/-- What follows a block's statements: nothing, or the stores of `evm_revert_word` and its
    revert (no `evm_return_code` in a section with a reserve). -/
theorem FnUnp.tshape (U : FnUnp src low r fn fr fl e me be rs)
    (hnoret : ∀ b ∈ fn.f.blocks, ∀ o l, b.term ≠ .returnCode o l) :
    ∀ b ∈ fn.f.blocks, ∀ mb ms cs, fn.pos b b.body.length = some (mb, ms, cs) →
      ∀ mblk, fn.c.mf.block? mb = some mblk →
        ms = [] ∨ ((∀ s ∈ ms, LowStmt s) ∧ mblk.term = .evmRevert (imm 0) (imm 36)) := by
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
    refine Or.inr ⟨?_, hmt⟩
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
  obtain ⟨hnofix, hnoret, hres⟩ := s9_facts hS.s9 hsp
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
  have hfpR : ∀ x ∈ ownRanges ((secX src r).rangesAt fn.k) fn.f ++
      heapRanges ((secX src r).rangesAt fn.k) fn.f, x ∈ fn.F.fpf := by
    intro x hx
    rw [U.hfpf]
    obtain ⟨h1, h2, -⟩ := fpOk_get hS.fp U.memP
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx
  refine ⟨U.hname hS.hints, U.hsrc, fun b hb => U.blk hb, fun b hb => U.walks hb, U.entryObl E.I,
    U.phiObl hS E.I, ?_, U.termObl hS E.I E.c, U.tshape hmf, hX.qEntry, hX.qStep, hX.qEdge, hRs,
    ?_, ?_⟩
  · refine U.stmtOblSp hc hcd hcM hRs ?_ ?_
    · intro kg fg hkg
      obtain ⟨-, fr', fl', e', me', be', rs', U'⟩ := fn_unp hc hkg
      rw [hFP]
      exact fpTable_get U'
    · intro x base rule hl
      rw [hfr] at hl
      exact hnofix _ U.memP x _ (lookup_mem hl) base rule rfl
  · intro rg hrg
    rw [hrs] at hrg
    rw [U.hfpf]
    exact (fpOk_get hS.fp U.memP).2.2.1 rg hrg
  · intro s rr hf
    rw [U.hR] at hf
    have hsite := rangesOf_sites (by rwa [rangesAt_eq U.memP] at hf)
    have hmem := mem_ownHeap hsite hf
    refine ⟨hfpR _ hmem, fun rg hrg => ?_⟩
    rw [hrs] at hrg
    exact (disjoint_iff _ _).mp (List.all_eq_true.mp (hres _ U.memP rg hrg).2.2 rr hmem)

end fn

end Fe.Sonatina.Stage3.Place
