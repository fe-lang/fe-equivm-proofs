import Fe.Sonatina.Stage3.Place.SpillSound

/-!
# S-3 for one section (`place_lower_sound_spills`)

The obligations of a function of a checked section (`fnOkSp_of`), with the section's spill
reserves or with none, and the statement: every `ExecSp` run of the section's entry function from
the entry free-pointer store is matched by a run of H.
-/

namespace Fe.Sonatina.Stage3.Place

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

theorem firstOf_of_findIdx {l : List HFunc} {n : String} {k : Nat} {f : HFunc}
    (hk : l.findIdx? (·.name == n) = some k) (hf : l[k]? = some f) :
    f.name = n ∧ firstOf (·.name) l k f.name = true := by
  obtain ⟨hlt, hp, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  have hfk : l[k] = f := by rw [List.getElem?_eq_getElem hlt] at hf; exact Option.some.inj hf
  rw [hfk] at hp
  have hn : f.name = n := by simpa using hp
  refine ⟨hn, ?_⟩
  unfold firstOf
  rw [hf]
  simp only [beq_self_eq_true, Bool.true_and, List.all_eq_true, bne_iff_ne, ne_eq]
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [List.length_take] at hj
  have hjk : j < k := lt_of_lt_of_le hj (min_le_left _ _)
  have := hbefore j hjk
  rw [List.getElem_take]
  simpa [hn] using this

theorem exec_mstore64 (I : Fe.EVM.Env) (w : World) (ep : Nat) :
    (mstore (UInt256.ofNat 0x40) (UInt256.ofNat ep)).exec I w = some (.ok ((),
      { w with memory := (UInt256.ofNat ep).toByteArray.write 0 w.memory 64 32 })) := by
  simp [Fe.EVM.mstore, toNat_ofNat_lt (show 64 < W by unfold W; norm_num)]

/-- The invariant at the section's start, after the entry free-pointer store. -/
theorem inv_init {src : HSection} {low : Module} {efp : Option Nat} {r : Record}
    (hS : SecChecked src low efp r) (w : World) (m : ByteArray)
    (hm : ∀ e, efp = some e → fpWord m = e) :
    Inv (secS src r efp) (State.init w) { w with memory := m } ⟨fun _ => 0, fun _ => False, fun _ => False⟩ where
  world := by cases w; rfl
  live_lt _ h := h.elim
  heap_live _ h := h.elim
  heap_has _ h := h.elim
  bytes_size _ _ h := by simp [State.init] at h
  exact _ h := by simp [State.init] at h
  zero _ h := by simp [State.init] at h
  bound _ h := h.elim
  disj _ _ h := h.elim
  bytes _ h := h.elim
  frags _ h := h.elim
  e96 hh := by
    obtain ⟨e, he, h60, -⟩ := hS.s1' hh
    show 0x60 ≤ efp.getD 0
    rw [he]; exact h60
  heap_floor _ h := h.elim
  fp hh := by
    obtain ⟨e, he, -, -⟩ := hS.s1' hh
    have hfp := hm e he
    refine ⟨?_, ?_, fun _ h => h.elim⟩
    · show efp.getD 0 ≤ _; rw [he, hfp]; rfl
    · show fpWord m ≤ secF0 (secP src r) efp + 0
      rw [hfp, Nat.add_zero]
      have := secS_e_le (src := src) (r := r) (efp := efp)
      simpa [secS, he] using this
  frame _ _ h := h.elim
  noheap _ _ h := h.elim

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

/-- The footprint table at the name of a function of the section is the function's. -/
theorem mkFn_fp {src : HSection} {low : Module} {r : Record} {efp : Option Nat} {k : Nat}
    {fg : Fn} (hc : check src low efp r = true) (hk : mkFn src low r k = some fg) :
    (fpTable src r).get fg.f.name = fg.F.fpf := by
  obtain ⟨-, fr, fl, e, me, be, rs, U⟩ := fn_unp hc hk
  exact fpTable_get U

/-- Every function of a section the check accepts satisfies the obligations of the simulation
    against `ExecSp`, with the section's spill reserves and fixed slots or with none. -/
theorem fnOkSp_of {src : HSection} {low : Module} {r : Record} {efp : Option Nat} {k : Nat}
    {fn : Fn} (hc : check src low efp r = true) (hk : mkFn src low r k = some fn) {E : SpEnv}
    (hcd : E.I.calldata.size < W) (hcM : E.c.symbol = fun s => src.symbols.lookup s)
    (hRes : (E.Res = (resTable src r).get ∧ E.Slots = (slotTable src r).get) ∨
      (E.Res = (fun _ => []) ∧ E.Slots = fun _ => []))
    (hFP : E.FP = (fpTable src r).get) :
    FnOkSp src (secS src r efp) (secX src r).derived FixInv low E (mkFn src low r) fn := by
  have hS := check_facts hc
  obtain ⟨-, fr, fl, e, me, be, rs, U⟩ := fn_unp hc hk
  have hname : fn.c.mf.name = fn.f.name := Module.func_name (U.hname hS.hints)
  have h9 := s9_facts hS.s9
  -- The function's reserve and slots are its record's; every function's are some record's.
  have hres : ∀ rg ∈ E.Res fn.c.mf.name, rg ∈ reserveRanges r fr := by
    intro rg hrg
    rcases hRes with ⟨h, -⟩ | ⟨h, -⟩
    · rwa [hname, h, resTable_get U] at hrg
    · rw [h] at hrg; cases hrg
  have hsl : ∀ x ∈ E.Slots fn.c.mf.name, x ∈ fr.slots := by
    intro x hx
    rcases hRes with ⟨-, h⟩ | ⟨-, h⟩
    · rwa [hname, h, slotTable_get U] at hx
    · rw [h] at hx; cases hx
  have hresA : ∀ n, ∀ rg ∈ E.Res n, ∃ kf ∈ secP src r, rg ∈ reserveRanges r kf.2.2 := by
    intro n rg hrg
    rcases hRes with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h] at hrg; exact resTable_mem hrg
    · rw [h] at hrg; cases hrg
  have hslA : ∀ n, ∀ x ∈ E.Slots n, ∃ kf ∈ secP src r, x ∈ kf.2.2.slots := by
    intro n x hx
    rcases hRes with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h] at hx; exact slotTable_mem hx
    · rw [h] at hx; cases hx
  -- With a slot, the section has fixed slots: no site starts below `64`, and the footprint has the
  -- slots and the scratch bytes.
  have hfs : ∀ x ∈ E.Slots fn.c.mf.name, r.fixedSlots = true := fun x hx =>
    h9.2.1 _ U.memP (List.ne_nil_of_mem (hsl x hx))
  have hx64 : ∀ x ∈ E.Slots fn.c.mf.name, x + 32 ≤ 0x40 := fun x hx => by
    rcases h9.1 _ U.memP x (hsl x hx) with rfl | rfl <;> norm_num
  have hsite : ∀ x ∈ E.Slots fn.c.mf.name, ∀ rr ∈ ownRanges ((secX src r).rangesAt fn.k) fn.f ++
      fixedRanges fr ((secX src r).rangesAt fn.k) fn.f ++
      heapRanges fr ((secX src r).rangesAt fn.k) fn.f ++ termRanges fr fn.f,
      Disj (x, x + 32) rr := by
    intro x hx rr hrr
    have h1 := h9.2.2.2.1 (hfs x hx) _ U.memP rr hrr
    have h2 := hx64 x hx
    unfold Disj
    rcases h1 with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl (by simp only; omega)))
  have hRs : ResOk (secS src r efp) (E.Res fn.c.mf.name) (E.Slots fn.c.mf.name) := by
    refine ⟨fun rg hrg => ?_, hx64⟩
    obtain ⟨hlo, hh, -⟩ := h9.2.2.2.2 _ U.memP rg (hres rg hrg)
    exact ⟨hlo, hh⟩
  -- Each range of the reserve misses the function's own ranges, fixed blocks, heap region and
  -- terminal buffers (rule S9).
  have hR9 : ∀ rg ∈ E.Res fn.c.mf.name, ∀ rr ∈ ownRanges ((secX src r).rangesAt fn.k) fn.f ++
      fixedRanges fr ((secX src r).rangesAt fn.k) fn.f ++
      heapRanges fr ((secX src r).rangesAt fn.k) fn.f ++ termRanges fr fn.f, Disj rg rr := by
    intro rg hrg rr hrr
    exact (disjoint_iff _ _).mp (List.all_eq_true.mp
      (h9.2.2.2.2 _ U.memP rg (hres rg hrg)).2.2 rr hrr)
  -- A section with `evm_return_code` has no reserve and no slot.
  have hrc : ∀ b ∈ fn.f.blocks, ∀ o l, b.term = .returnCode o l →
      ∀ n, E.Res n = [] ∧ E.Slots n = [] := by
    intro b hb o l ht n
    have hn := nil_of_returnCode hS.s9 U.memP hb ht n
    rcases hRes with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hn
    · rw [h1, h2]; exact ⟨rfl, rfl⟩
  -- The stores of the word terminators lie in the footprint's scratch ranges, or no word below
  -- `0x40` is protected.
  have hstores : StoresOk E fn := by
    intro b hb mb ms cs hp s hs ds a v he
    by_cases hfx : r.fixedSlots = true
    · left
      obtain ⟨mb₀, mblk₀, tbk, ms₀, cs₀, dss, tblk, -, hpos, htb, -, htblk, hto, -⟩ := U.walkOk hb
      rw [hpos] at hp
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl, -⟩ := hp
      have hsc := (fpOk_get hS.fp U.memP).2.2.2.2.2.2 hfx
      rw [U.hfpf]
      rcases termOk_stores hto s hs ds a v he with ⟨⟨s', wd, ht⟩, hlt⟩ | ⟨⟨wd, ht⟩, hlt⟩
      · exact ⟨(0, 36),
          hsc _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨b, hb, by simp [ht]⟩)),
          by simp, by simpa using hlt⟩
      · refine ⟨(0, 32), hsc _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨b, hb, ?_⟩)),
          by simp, by simpa using hlt⟩
        rcases ht with ht | ht <;> simp [ht]
    · right
      intro n
      refine ⟨?_, fun rg hrg => ?_⟩
      · rcases hE : E.Slots n with _ | ⟨x, xs⟩
        · rfl
        · obtain ⟨kf, hkf, hx⟩ := hslA n x (by rw [hE]; exact List.mem_cons_self)
          exact absurd (h9.2.1 kf hkf (List.ne_nil_of_mem hx)) hfx
      · obtain ⟨kf, hkf, hrg'⟩ := hresA n rg hrg
        rcases (h9.2.2.2.2 kf hkf rg hrg').1 with h1 | ⟨-, h1⟩ <;> omega
  refine ⟨U.hname hS.hints, U.hsrc, fun b hb => U.blk hb, fun b hb => U.walks hb, U.entryObl E.I,
    U.phiObl hS E.I, U.stmtOblSp hc hcd hcM hRs hrc hstores (fun rg hrg t ht => hR9 rg hrg t
      (List.mem_append_right _ ht)) (fun x hx t ht => hsite x hx t (List.mem_append_right _ ht))
      fun kg fg hkg => by rw [hFP]; exact mkFn_fp hc hkg,
    U.termObl hS E.I E.c, ?_, U.fixEntry, U.fixStep E.I, U.fixEdge E.I, hstores, hRs, ?_, ?_, ?_,
    ?_, U.bumpsEq, U.freshHeap, U.freshEdge hS⟩
  · intro b hb mb ms cs hp mblk hmblk
    rcases U.termShape b hb mb ms cs hp mblk hmblk with h | h | ⟨⟨o, l, ht⟩, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hrc b hb o l ht, h⟩)
  · intro rg hrg
    rw [U.hfpf]
    exact (fpOk_get hS.fp U.memP).2.2.1 rg (hres rg hrg)
  · intro x hx
    rw [U.hfpf]
    exact (fpOk_get hS.fp U.memP).2.2.2.2.2.2 (hfs x hx) _
      (List.mem_append_left _ (List.mem_map_of_mem (hsl x hx)))
  · intro s rr hf
    rw [U.hR] at hf
    have hsite' := rangesOf_sites (by rwa [rangesAt_eq U.memP] at hf)
    have hmem := mem_ranges (fr := fr) hsite' hf
    refine ⟨?_, fun rg hrg => ?_⟩
    · rw [U.hfpf]
      have h := fpOk_get hS.fp U.memP
      rcases hmem with hm | hm | hm
      · exact h.1 rr hm
      · exact h.2.2.2.2.1 rr hm
      · exact h.2.1 rr hm
    · refine hR9 rg hrg rr ?_
      rcases hmem with hm | hm | hm
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))
      · exact List.mem_append_left _ (List.mem_append_right _ hm)
  · intro s rr hf x hx
    rw [U.hR] at hf
    have hsite' := rangesOf_sites (by rwa [rangesAt_eq U.memP] at hf)
    refine hsite x hx rr ?_
    rcases mem_ranges (fr := fr) hsite' hf with hm | hm | hm
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm))
    · exact List.mem_append_left _ (List.mem_append_right _ hm)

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
    store, with the section's spill reserves and fixed slots or with none, is matched by a run of H
    of the section on the same call and feed. -/
theorem place_lower_sound_spills {src : HSection} {low : Module} {efp : Option Nat} {rec : Record}
    {symbols : List (String × Nat × Nat)} {entry : String} {res : String → List (Nat × Nat)}
    {slots : String → List Nat} (hc : check src low efp rec = true)
    (hres : (res = (resTable src rec).get ∧ slots = (slotTable src rec).get) ∨
      (res = (fun _ => []) ∧ slots = fun _ => []))
    (hsym : symbols = src.symbols) (hentry : entry = src.entry) :
    ∀ I σ A feed r, I.calldata.size < 2 ^ 256 →
      ExecSpRun ⟨low, ⟨(symbols.lookup ·), low.fixedEnd, low.structs⟩, I, res,
        (fpTable src rec).get, slots⟩ efp entry (World.init σ A feed) r →
      ∃ out, ExecFunc src I src.entry [] (State.init (World.init σ A feed)) (.halt out) ∧
        Matches out r := by
  intro I σ A feed r hcd h
  have hS := check_facts hc
  set E : SpEnv := ⟨low, ⟨(symbols.lookup ·), low.fixedEnd, low.structs⟩, I, res,
    (fpTable src rec).get, slots⟩ with hE
  have hcM : E.c.symbol = fun s => src.symbols.lookup s := by rw [hE]; subst hsym; rfl
  obtain ⟨kE, e₀, hkE, he₀, hpar⟩ := hS.entry
  obtain ⟨hname, hfirst⟩ := firstOf_of_findIdx hkE he₀
  obtain ⟨fnE, hmk, hfE⟩ := mkFn_some hc he₀ hfirst
  have hall : ∀ kg fg, mkFn src low rec kg = some fg →
      FnOkSp src (secS src rec efp) (secX src rec).derived FixInv low E (mkFn src low rec) fg :=
    fun kg fg hk => fnOkSp_of hc hk hcd hcM hres rfl
  have hFP : ∀ kg fg, mkFn src low rec kg = some fg → E.FP fg.f.name = fg.F.fpf :=
    fun kg fg hk => mkFn_fp hc hk
  obtain ⟨w₁, hpre, e, rfl, hrun⟩ := h
  have hw₁ := entry_store_world hpre
  have hm : ∀ e, efp = some e → fpWord w₁.memory = e := by
    intro e he
    have hep : e < 2 ^ 32 := hS.s45'.2.1 e he
    subst he
    rw [hw₁]
    simp only [entryMem]
    rw [fpWord_mstore, Nat.mod_eq_of_lt (lt_of_lt_of_le hep (by unfold W; norm_num))]
  have hinv : Inv (secS src rec efp) (State.init (World.init σ A feed)) w₁
      ⟨fun _ => 0, fun _ => False, fun _ => False⟩ := by
    rw [hw₁] at hm ⊢
    exact inv_init hS _ _ hm
  have hArg : ArgRelSp (secS src rec efp) fnE ⟨fun _ => 0, fun _ => False, fun _ => False⟩
      (State.init (World.init σ A feed)) [] [] := by
    refine ⟨⟨by rw [hfE, hpar]; rfl, by rw [hfE, hpar]; rfl, fun j p v a hp _ _ => ?_⟩,
      fun v hv => absurd hv List.not_mem_nil⟩
    rw [hfE, hpar] at hp; cases hp
  -- The entry function starts with the free pointer at the entry value.
  have hfr : fnE.exactFn → fpWord w₁.memory = (secS src rec efp).e := by
    intro hex
    obtain ⟨-, fr, fl, e', me, be, rs, U⟩ := fn_unp hc hmk
    have hany : ((secP src rec).any fun (_, f, fr) => fr.hasExact f) = true :=
      List.any_eq_true.mpr ⟨(fnE.k, fnE.f, fr), U.memP, by simpa [Fn.exactFn, U.frec] using hex⟩
    obtain ⟨e, he, -, -⟩ := hS.s1' (hasHeap_of_hasExact hany)
    rw [hm e he]
    simp [secS, he]
  have hen : fnE.f.name = entry := by rw [hfE, hname, hentry]
  obtain ⟨fo, hex, hfo⟩ := callPSp_execSp (E := E) rfl hall hFP hrun kE fnE hmk hen [] _ _ hinv
    ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩ hArg hfr
  rw [hentry] at hex
  rcases hfo with ⟨o, rfl, hx⟩ | ⟨_, _, _, _, _, heq, _⟩
  · refine ⟨o, hex, ?_⟩
    rcases hx with hx | hx | ⟨e', he', hm⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · cases he'; exact hm
  · cases heq

end fn

end Fe.Sonatina.Stage3.Place
