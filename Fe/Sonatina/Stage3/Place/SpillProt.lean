import Fe.Sonatina.Stage3.Place.Sim
import Fe.Sonatina.Steps.SpillSteps

/-!
# Spill reserves and the simulation's ghost (S-3)

A run of `ExecSp` may change the bytes of a function's reserve, outside the words `inh` its callers
protect, between any two statements, and those of its fixed slots where the IR has no data in them
(`SlotHavoc`).  The simulation's invariant (`Inv`) holds of the changed world if no live block of
the ghost meets the bytes changed (`inv_havoc`).  `ProtOk` says so of the reserve, the slots and the
protected words: `inh` is out of the heap, out of the function's footprint, and no live block meets
it, the reserve or the slots; each protected word is a word of some function's reserve or a fixed
slot word.

A call keeps it by shrinking the ghost: the callee gets the live blocks that miss its footprint
(`gCall`: the callee's reserve is in it), and the caller gets back those it had that the callee
has not dropped, and the heap blocks (`gRet`: the callee's own blocks, which its footprint covers,
may meet the caller's reserve).  A block the ghost drops is one no value of the simulation points
into (`OrigOk`: a pointer is into a heap block, or one that misses the footprint, or one within a
range of the function's own).
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-! ## The ghost with fewer live blocks -/

/-- The ghost with the live blocks `live'`. -/
def Ghost.shrink (g : Ghost) (live' : Nat → Prop) : Ghost := { g with live := live' }

theorem Ghost.shrink_rg (g : Ghost) (live' : Nat → Prop) (st : H.State) (b : Nat) :
    (g.shrink live').rg st b = g.rg st b := rfl

/-- Fewer live blocks keep the invariant, if the heap blocks stay live. -/
theorem inv_shrink {S : SecFacts} {hst : H.State} {w : World} {g : Ghost}
    (hI : Inv S hst w g) {live' : Nat → Prop} (hsub : ∀ b, live' b → g.live b)
    (hheap : ∀ b, g.heap b → live' b) : Inv S hst w (g.shrink live') :=
  { hI with
    live_lt := fun b hb => hI.live_lt b (hsub b hb)
    heap_live := hheap
    bound := fun b hb => hI.bound b (hsub b hb)
    disj := fun b b' hb hb' hne => hI.disj b b' (hsub b hb) (hsub b' hb') hne
    bytes := fun b hb => hI.bytes b (hsub b hb)
    frags := fun b hb => hI.frags b (hsub b hb)
    frame := fun hh b hb => hI.frame hh b (hsub b hb) }

/-! ## What the reserve and the protected words need -/

/-- The words a function's callers protect: each is a word of some function's reserve, at or
    above `0x60` (or `0x40` in a section without a heap) and below the heap floor, or a fixed slot
    word, below `0x40`; they miss its footprint, and no live block of the ghost meets them. -/
structure InhOk (S : SecFacts) (E : SpEnv) (fpf : List Range) (inh : List Nat) (g : Ghost)
    (hst : H.State) : Prop where
  inh_lo : ∀ x ∈ inh, ((0x60 ≤ x ∨ (S.hasHeap = false ∧ 0x40 ≤ x)) ∧
    (S.hasHeap = true → x + 32 ≤ S.e)) ∨ x + 32 ≤ 0x40
  inh_fp : ∀ x ∈ inh, ∀ r ∈ fpf, r.2 ≤ x ∨ x + 32 ≤ r.1
  inh_live : ∀ x ∈ inh, ∀ b, g.live b → Disj (x, x + 32) (g.rg hst b)
  inh_res : ∀ x ∈ inh, (∃ n, ∃ r ∈ E.Res n, r.1 ≤ x ∧ x + 32 ≤ r.2) ∨ ∃ n, x ∈ E.Slots n

/-- The protected words, and no live block meets the reserve or the fixed slots of function `f`. -/
structure ProtOk (S : SecFacts) (E : SpEnv) (fpf : List Range) (f : String) (inh : List Nat)
    (g : Ghost) (hst : H.State) : Prop extends InhOk S E fpf inh g hst where
  res_live : ∀ r ∈ E.Res f, ∀ b, g.live b → Disj r (g.rg hst b)
  slot_live : ∀ x ∈ E.Slots f, ∀ b, g.live b → Disj (x, x + 32) (g.rg hst b)

/-- The facts of the checks about a reserve and fixed slots: the reserve is at or above `0x60` (or
    `0x40` in a section without a heap), and below the heap floor if there is a heap; the slots
    are below `0x40` (rule S9). -/
structure ResOk (S : SecFacts) (Res : List Range) (Slots : List Nat) : Prop where
  lo : ∀ r ∈ Res, (0x60 ≤ r.1 ∨ (S.hasHeap = false ∧ 0x40 ≤ r.1)) ∧ (S.hasHeap = true → r.2 ≤ S.e)
  slots : ∀ x ∈ Slots, x + 32 ≤ 0x40

/-- With a heap, a range of the reserve is at or above `0x60`. -/
theorem ResOk.lo60 {S : SecFacts} {Res : List Range} {Slots : List Nat} (h : ResOk S Res Slots)
    (hh : S.hasHeap = true) : ∀ r ∈ Res, 0x60 ≤ r.1 := fun r hr => by
  rcases (h.lo r hr).1 with h1 | ⟨h1, -⟩
  · exact h1
  · rw [hh] at h1; cases h1

/-- A range of the reserve is at or above `0x40`. -/
theorem ResOk.lo40 {S : SecFacts} {Res : List Range} {Slots : List Nat} (h : ResOk S Res Slots) :
    ∀ r ∈ Res, 0x40 ≤ r.1 := fun r hr => by
  rcases (h.lo r hr).1 with h1 | ⟨-, h1⟩ <;> omega

/-- With a heap, a protected word lies below the heap floor. -/
theorem InhOk.lo_e {S : SecFacts} {E : SpEnv} {fpf : List Range} {inh : List Nat} {g : Ghost}
    {hst : H.State} (hP : InhOk S E fpf inh g hst) {hst' : H.State} {w' : World} {g' : Ghost}
    (hI : Inv S hst' w' g') : ∀ x ∈ inh, S.hasHeap = true → x + 32 ≤ S.e := fun x hx hh => by
  rcases hP.inh_lo x hx with ⟨-, h⟩ | h
  · exact h hh
  · have := hI.e96 hh; omega

/-- With a heap, a protected word misses the free-pointer word `[0x40, 0x60)`. -/
theorem InhOk.fp_miss {S : SecFacts} {E : SpEnv} {fpf : List Range} {inh : List Nat} {g : Ghost}
    {hst : H.State} (hP : InhOk S E fpf inh g hst) (hh : S.hasHeap = true) :
    ∀ x ∈ inh, 0x60 ≤ x ∨ x + 32 ≤ 0x40 := fun x hx => by
  rcases hP.inh_lo x hx with ⟨h1 | ⟨h1, -⟩, -⟩ | h
  · exact Or.inl h1
  · rw [hh] at h1; cases h1
  · exact Or.inr h

/-- With no reserve and no fixed slot anywhere, no word is protected. -/
theorem InhOk.nil_of {S : SecFacts} {E : SpEnv} {fpf : List Range} {inh : List Nat} {g : Ghost}
    {hst : H.State} (hP : InhOk S E fpf inh g hst) (h : ∀ n, E.Res n = [] ∧ E.Slots n = []) :
    inh = [] := by
  rcases inh with _ | ⟨x, xs⟩
  · rfl
  · rcases hP.inh_res x List.mem_cons_self with ⟨n, r, hr, -⟩ | ⟨n, hn⟩
    · rw [(h n).1] at hr; cases hr
    · rw [(h n).2] at hn; cases hn

/-- A heap block misses the reserve and the protected words. -/
theorem heap_disj {S : SecFacts} {hst : H.State} {w : World} {g : Ghost} (hI : Inv S hst w g)
    {b : Nat} (hb : g.heap b) {r : Nat × Nat} (hr : S.hasHeap = true → r.2 ≤ S.e) :
    Disj r (g.rg hst b) := by
  have h1 := hI.heap_floor b hb
  have h2 := hr (hI.heap_has b hb)
  unfold Disj Ghost.rg; simp only; omega

/-- A byte a slot havoc changes is in the reserve, or in a slot word. -/
theorem SlotHavoc.changed {E : SpEnv} {f : String} {inh : List Nat} {w w' : World}
    (hv : SlotHavoc E f inh w w') {x : Nat} (hne : byteAt w'.memory x ≠ byteAt w.memory x) :
    (∃ r ∈ E.Res f, r.1 ≤ x ∧ x < r.2) ∨ ∃ y ∈ E.Slots f, y ≤ x ∧ x < y + 32 := by
  obtain ⟨⟨r, hr, h1, h2⟩, -⟩ := hv.2 _ hne
  rcases List.mem_append.mp hr with hr | hr
  · exact Or.inl ⟨r, hr, h1, h2⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact Or.inr ⟨y, hy, h1, h2⟩

/-- A slot havoc keeps the free-pointer word where there is a heap. -/
theorem SlotHavoc.fpWord {S : SecFacts} {E : SpEnv} {f : String} {inh : List Nat} {w w' : World}
    (hRs : ResOk S (E.Res f) (E.Slots f)) (hh : S.hasHeap = true) (hv : SlotHavoc E f inh w w') :
    fpWord w'.memory = fpWord w.memory := by
  apply fpWord_congr
  intro k hk
  by_contra hne
  rcases SlotHavoc.changed hv hne with ⟨r, hr, h1, h2⟩ | ⟨y, hy, h1, h2⟩
  · have := hRs.lo60 hh r hr; omega
  · have := hRs.slots y hy; omega

/-- A slot havoc of function `f` keeps the invariant. -/
theorem inv_havoc {S : SecFacts} {E : SpEnv} {hst : H.State} {w w' : World} {g : Ghost}
    {fpf : List Range} {f : String} {inh : List Nat} (hI : Inv S hst w g)
    (hP : ProtOk S E fpf f inh g hst) (hRs : ResOk S (E.Res f) (E.Slots f))
    (hv : SlotHavoc E f inh w w') : Inv S hst w' g := by
  have hbytes : ∀ x, ∀ b, g.live b → x < hst.bsize b → mem w'.memory (g.j b + x) = mem w.memory (g.j b + x) := by
    intro x b hb hx
    by_contra hne
    rcases SlotHavoc.changed hv hne with ⟨r, hr, h1, h2⟩ | ⟨y, hy, h1, h2⟩
    · have := hP.res_live r hr b hb
      unfold Disj Ghost.rg at this; simp only at this; omega
    · have := hP.slot_live y hy b hb
      unfold Disj Ghost.rg at this; simp only at this; omega
  refine { hI with
    world := ?_
    bytes := fun b hb i hi => by rw [hbytes i b hb hi]; exact hI.bytes b hb i hi
    fp := fun hh => ?_ }
  · have : { w' with memory := hst.world.memory } = { w with memory := hst.world.memory } := by
      conv_lhs => rw [hv.1]
    exact this.trans hI.world
  · have he : fpWord w'.memory = fpWord w.memory := SlotHavoc.fpWord hRs hh hv
    obtain ⟨h1, h2, h3⟩ := hI.fp hh
    exact ⟨he ▸ h1, he ▸ h2, fun b hb => he ▸ h3 b hb⟩

/-- A statement that keeps the reserve, the slots and the protected words as they were is a step
    of the run, in the sense of `ExecSp`: the words changed by a step that is local to the live
    blocks (and the free-pointer word, for a heap bump, in a section with a heap) miss them. -/
theorem writeLocal_kept {S : SecFacts} {E : SpEnv} {hst : H.State} {w w' : World} {g : Ghost}
    {fpf : List Range} {f : String} {inh : List Nat} {s : Stmt} (hP : ProtOk S E fpf f inh g hst)
    (hRs : ResOk S (E.Res f) (E.Slots f)) (hwl : WriteLocalB g hst w w')
    (hwl' : WriteLocal g hst w w' ∨ S.hasHeap = true) :
    Kept (KeptBy E f inh s) w w' := by
  have hlive : ∀ x, KeptBy E f inh s x → ∀ b, g.live b →
      ¬ (g.j b ≤ x ∧ x < g.j b + hst.bsize b) := by
    rintro x hx b hb ⟨h1, h2⟩
    rcases hx with ⟨y, hy, h3, h4⟩ | ⟨r, hr, h3, h4⟩ | ⟨-, y, hy, h3, h4⟩
    · have := hP.inh_live y hy b hb
      unfold Disj Ghost.rg at this; simp only at this; omega
    · have := hP.res_live r hr b hb
      unfold Disj Ghost.rg at this; simp only at this; omega
    · have := hP.slot_live y hy b hb
      unfold Disj Ghost.rg at this; simp only at this; omega
  intro x hx
  rcases hwl' with hwl' | hh
  · exact hwl' x fun ⟨b, hb, h1, h2⟩ => hlive x hx b hb ⟨h1, h2⟩
  · apply hwl x
    rintro (⟨h1, h2⟩ | ⟨b, hb, h3, h4⟩)
    · rcases hx with ⟨y, hy, h3, h4⟩ | ⟨r, hr, h3, h4⟩ | ⟨-, y, hy, h3, h4⟩
      · rcases hP.fp_miss hh y hy with h | h <;> omega
      · have := hRs.lo60 hh r hr; omega
      · have := hRs.slots y hy; omega
    · exact hlive x hx b hb ⟨h3, h4⟩

/-! ## The ghost across a call -/

/-- The ghost a callee of footprint `fp` gets: the heap blocks, and the live blocks that miss
    the footprint. -/
def gCall (fp : List Range) (g : Ghost) (hst : H.State) : Ghost :=
  g.shrink fun b => g.live b ∧ (g.heap b ∨ ∀ r ∈ fp, Disj r (g.rg hst b))

/-- The ghost the caller (of ghost `g` at the call) gets back from the callee's `g'`: the heap
    blocks, and the blocks the caller had that are still live. -/
def gRet (g g' : Ghost) (hst : H.State) : Ghost :=
  g'.shrink fun b => g'.live b ∧ (g'.heap b ∨ (b < hst.blocks.size ∧ g.live b))

theorem gCall_inv {S : SecFacts} {hst : H.State} {w : World} {g : Ghost} (fp : List Range)
    (hI : Inv S hst w g) : Inv S hst w (gCall fp g hst) :=
  inv_shrink hI (fun _ hb => hb.1) fun b hb => ⟨hI.heap_live b hb, Or.inl hb⟩

/-- At a call: the callee's reserve is in its footprint, so no block of the shrunk ghost meets it
    (a heap block is above it, rule S9), and the protected words are as the caller's. -/
theorem protOk_gCall {S : SecFacts} {E : SpEnv} {hst : H.State} {w : World} {g : Ghost}
    {fp : List Range} {f : String} {inh : List Nat} (hI : Inv S hst w g)
    (hP : InhOk S E fp inh g hst) (hRfp : ∀ r ∈ E.Res f, r ∈ fp)
    (hSfp : ∀ x ∈ E.Slots f, (x, x + 32) ∈ fp) (hRs : ResOk S (E.Res f) (E.Slots f)) :
    ProtOk S E fp f inh (gCall fp g hst) hst where
  inh_lo := hP.inh_lo
  inh_fp := hP.inh_fp
  inh_res := hP.inh_res
  inh_live x hx b hb := hP.inh_live x hx b hb.1
  res_live r hr b hb := by
    rcases hb.2 with hh | hh
    · exact heap_disj hI hh (hRs.lo r hr).2
    · exact hh r (hRfp r hr)
  slot_live x hx b hb := by
    rcases hb.2 with hh | hh
    · exact heap_disj hI hh fun hh' => by
        have := hRs.slots x hx; have := hI.e96 hh'; simp only; omega
    · exact hh _ (hSfp x hx)

theorem gRet_inv {S : SecFacts} {hst hst' : H.State} {w' : World} {g g' : Ghost}
    (hI : Inv S hst' w' g') : Inv S hst' w' (gRet g g' hst) :=
  inv_shrink hI (fun _ hb => hb.1) fun b hb => ⟨hI.heap_live b hb, Or.inl hb⟩

/-- The ghost the callee returns, shrunk, extends the caller's ghost at the call. -/
theorem gRet_le {fp : List Range} {g g' : Ghost} {hst hst' : H.State}
    (hlt : ∀ b, g.live b → b < hst.blocks.size) (hle : GhostLe fp (gCall fp g hst) g' hst hst') :
    GhostLe fp g (gRet g g' hst) hst hst' where
  size := hle.size
  j b hb := hle.j b hb
  bsize b hb := hle.bsize b hb
  addr b hb := hle.addr b hb
  heap b hb := hle.heap b hb
  live b hb hd := by
    have hc : (gCall fp g hst).live b := ⟨hb, Or.inr hd⟩
    exact ⟨hle.live b hc hd, Or.inr ⟨hlt b hb, hb⟩⟩

/-- A step of the function keeps the protection: the blocks it makes live lie in its sites'
    ranges, which its footprint holds and its reserve misses. -/
theorem protOk_step {S : SecFacts} {E : SpEnv} {F : Frame} {fpf : List Range} {f : String}
    {inh : List Nat} {g g' : Ghost} {hst hst' : H.State} {w w' : World}
    (hP : ProtOk S E fpf f inh g hst)
    (hI : Inv S hst w g) (hI' : Inv S hst' w' g') (hle : GhostLe fpf g g' hst hst')
    (hnew : NewLive F g g' hst')
    (hRn : ∀ s rr, F.R.find? s = some rr → rr ∈ fpf ∧ ∀ r ∈ E.Res f, Disj r rr)
    (hSn : ∀ s rr, F.R.find? s = some rr → ∀ x ∈ E.Slots f, Disj (x, x + 32) rr)
    (hRs : ResOk S (E.Res f) (E.Slots f)) : ProtOk S E fpf f inh g' hst' where
  inh_lo := hP.inh_lo
  inh_fp := hP.inh_fp
  inh_res := hP.inh_res
  inh_live x hx b hb := by
    by_cases hg : g.live b
    · rw [hle.rg (hI.live_lt b hg)]; exact hP.inh_live x hx b hg
    · rcases hnew b hb hg with hh | ⟨s, rr, hs, hw⟩
      · exact heap_disj hI' hh (hP.lo_e hI' x hx)
      · have := hP.inh_fp x hx rr (hRn s rr hs).1
        have hd : Disj (x, x + 32) rr := by unfold Disj; simp only; omega
        exact hd.of_sub hw
  res_live r hr b hb := by
    by_cases hg : g.live b
    · rw [hle.rg (hI.live_lt b hg)]; exact hP.res_live r hr b hg
    · rcases hnew b hb hg with hh | ⟨s, rr, hs, hw⟩
      · exact heap_disj hI' hh (hRs.lo r hr).2
      · exact ((hRn s rr hs).2 r hr).of_sub hw
  slot_live x hx b hb := by
    by_cases hg : g.live b
    · rw [hle.rg (hI.live_lt b hg)]; exact hP.slot_live x hx b hg
    · rcases hnew b hb hg with hh | ⟨s, rr, hs, hw⟩
      · exact heap_disj hI' hh fun hh' => by
          have := hRs.slots x hx; have := hI'.e96 hh'; simp only; omega
      · exact (hSn s rr hs x hx).of_sub hw

/-- The caller's protection after a call, from the ghost the callee returns, shrunk. -/
theorem protOk_ret {S : SecFacts} {E : SpEnv} {fpf : List Range} {f : String} {inh : List Nat}
    {g g₂ : Ghost} {hst hst' : H.State} {w' : World} (hP : ProtOk S E fpf f inh g hst)
    (hI₂ : Inv S hst' w' g₂) (hle : GhostLe fpf g g₂ hst hst')
    (hsh : ∀ b, g₂.live b → g₂.heap b ∨ (b < hst.blocks.size ∧ g.live b))
    (hRs : ResOk S (E.Res f) (E.Slots f)) : ProtOk S E fpf f inh g₂ hst' where
  inh_lo := hP.inh_lo
  inh_fp := hP.inh_fp
  inh_res := hP.inh_res
  inh_live x hx b hb := by
    rcases hsh b hb with hh | ⟨hlt, hg⟩
    · exact heap_disj hI₂ hh (hP.lo_e hI₂ x hx)
    · rw [hle.rg hlt]; exact hP.inh_live x hx b hg
  res_live r hr b hb := by
    rcases hsh b hb with hh | ⟨hlt, hg⟩
    · exact heap_disj hI₂ hh (hRs.lo r hr).2
    · rw [hle.rg hlt]; exact hP.res_live r hr b hg
  slot_live x hx b hb := by
    rcases hsh b hb with hh | ⟨hlt, hg⟩
    · exact heap_disj hI₂ hh fun hh' => by
        have := hRs.slots x hx; have := hI₂.e96 hh'; simp only; omega
    · rw [hle.rg hlt]; exact hP.slot_live x hx b hg

end Fe.Sonatina.Stage3.Place
