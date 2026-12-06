import Fe.Sonatina.Stage3.Place.Sim
import Fe.Sonatina.Steps.SpillSteps

/-!
# Spill reserves and the simulation's ghost (S-3)

A run of `ExecSp` may change the bytes of a function's reserve `Res`, outside the words `inh` its
callers protect, between any two statements (`Havoc`).  The simulation's invariant (`Inv`) holds
of the changed world if no live block of the ghost meets the bytes changed (`inv_havoc`).
`ProtOk` says so of the reserve and the protected words: `inh` is out of the heap, out of the
function's footprint, and no live block meets it or the reserve.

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

/-- The words a function's callers protect are above `0x60` and below the heap floor, they miss
    its footprint, and no live block of the ghost meets them; there are some only in a section with
    a spill reserve (they are words of a caller's reserve). -/
structure InhOk (S : SecFacts) (fpf : List Range) (inh : List Nat) (g : Ghost)
    (hst : H.State) : Prop where
  inh_lo : ∀ x ∈ inh, 0x60 ≤ x ∧ (S.hasHeap = true → x + 32 ≤ S.e)
  inh_fp : ∀ x ∈ inh, ∀ r ∈ fpf, r.2 ≤ x ∨ x + 32 ≤ r.1
  inh_live : ∀ x ∈ inh, ∀ b, g.live b → Disj (x, x + 32) (g.rg hst b)
  inh_spills : inh ≠ [] → S.spills = true

/-- The protected words, and no live block meets the function's reserve `Res`. -/
structure ProtOk (S : SecFacts) (fpf Res : List Range) (inh : List Nat) (g : Ghost)
    (hst : H.State) : Prop extends InhOk S fpf inh g hst where
  res_live : ∀ r ∈ Res, ∀ b, g.live b → Disj r (g.rg hst b)

/-- The facts of the checks about a reserve: it is above `0x60`, and below the heap floor if
    there is a heap (rule S9); it is nonempty only in a section with a spill reserve. -/
structure ResOk (S : SecFacts) (Res : List Range) : Prop where
  lo : ∀ r ∈ Res, 0x60 ≤ r.1 ∧ (S.hasHeap = true → r.2 ≤ S.e)
  spills : Res ≠ [] → S.spills = true

/-- In a section without a spill reserve, the reserve and the protected words are empty. -/
theorem ProtOk.nil {S : SecFacts} {fpf Res : List Range} {inh : List Nat} {g : Ghost}
    {hst : H.State} (hP : ProtOk S fpf Res inh g hst) (hRs : ResOk S Res) (hs : S.spills = false) :
    inh = [] ∧ Res = [] := by
  refine ⟨?_, ?_⟩
  · by_contra h; rw [hP.inh_spills h] at hs; cases hs
  · by_contra h; rw [hRs.spills h] at hs; cases hs

/-- A heap block misses the reserve and the protected words. -/
theorem heap_disj {S : SecFacts} {hst : H.State} {w : World} {g : Ghost} (hI : Inv S hst w g)
    {b : Nat} (hb : g.heap b) {r : Nat × Nat} (hr : S.hasHeap = true → r.2 ≤ S.e) :
    Disj r (g.rg hst b) := by
  have h1 := hI.heap_floor b hb
  have h2 := hr (hI.heap_has b hb)
  unfold Disj Ghost.rg; simp only; omega

/-- A havoc of the reserve outside the protected words keeps the invariant. -/
theorem inv_havoc {S : SecFacts} {hst : H.State} {w w' : World} {g : Ghost} {fpf Res : List Range}
    {inh : List Nat} (hI : Inv S hst w g) (hP : ProtOk S fpf Res inh g hst)
    (hR : ∀ r ∈ Res, 0x60 ≤ r.1) (hv : Havoc Res inh w w') : Inv S hst w' g := by
  have hbytes : ∀ x, ∀ b, g.live b → x < hst.bsize b → mem w'.memory (g.j b + x) = mem w.memory (g.j b + x) := by
    intro x b hb hx
    by_contra hne
    obtain ⟨⟨r, hr, h1, h2⟩, -⟩ := hv.2 _ hne
    have := hP.res_live r hr b hb
    unfold Disj Ghost.rg at this; simp only at this; omega
  have hfp : ∀ k, k < 32 → mem w'.memory (64 + k) = mem w.memory (64 + k) := by
    intro k hk
    by_contra hne
    obtain ⟨⟨r, hr, h1, h2⟩, -⟩ := hv.2 _ hne
    have := hR r hr
    omega
  refine { hI with
    world := ?_
    bytes := fun b hb i hi => by rw [hbytes i b hb hi]; exact hI.bytes b hb i hi
    fp := fun hh => ?_ }
  · have : { w' with memory := hst.world.memory } = { w with memory := hst.world.memory } := by
      conv_lhs => rw [hv.1]
    exact this.trans hI.world
  · have he : fpWord w'.memory = fpWord w.memory := fpWord_congr hfp
    obtain ⟨h1, h2, h3⟩ := hI.fp hh
    exact ⟨he ▸ h1, he ▸ h2, fun b hb => he ▸ h3 b hb⟩

/-- A statement that keeps the reserve and the protected words as they were is a step of the
    run, in the sense of `ExecSp`: the words changed by a step that is local to the live blocks
    and below `0x60` miss them. -/
theorem writeLocal_kept {S : SecFacts} {hst : H.State} {w w' : World} {g : Ghost}
    {fpf Res : List Range} {inh : List Nat} (hP : ProtOk S fpf Res inh g hst)
    (hR : ∀ r ∈ Res, 0x60 ≤ r.1) (hwl : WriteLocalB g hst w w') :
    Kept (fun b => InWords inh b ∨ InRanges Res b) w w' := by
  intro x hx
  apply hwl x
  rintro (h | ⟨b, hb, h1, h2⟩)
  · rcases hx with ⟨y, hy, h3, h4⟩ | ⟨r, hr, h3, h4⟩
    · have := (hP.inh_lo y hy).1; omega
    · have := hR r hr; omega
  · rcases hx with ⟨y, hy, h3, h4⟩ | ⟨r, hr, h3, h4⟩
    · have := hP.inh_live y hy b hb
      unfold Disj Ghost.rg at this; simp only at this; omega
    · have := hP.res_live r hr b hb
      unfold Disj Ghost.rg at this; simp only at this; omega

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
theorem protOk_gCall {S : SecFacts} {hst : H.State} {w : World} {g : Ghost} {fp Res : List Range}
    {inh : List Nat} (hI : Inv S hst w g) (hP : InhOk S fp inh g hst)
    (hRfp : ∀ r ∈ Res, r ∈ fp) (hRs : ResOk S Res) :
    ProtOk S fp Res inh (gCall fp g hst) hst where
  inh_lo := hP.inh_lo
  inh_fp := hP.inh_fp
  inh_spills := hP.inh_spills
  inh_live x hx b hb := hP.inh_live x hx b hb.1
  res_live r hr b hb := by
    rcases hb.2 with hh | hh
    · exact heap_disj hI hh (hRs.lo r hr).2
    · exact hh r (hRfp r hr)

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
theorem protOk_step {S : SecFacts} {F : Frame} {fpf Res : List Range} {inh : List Nat}
    {g g' : Ghost} {hst hst' : H.State} {w w' : World} (hP : ProtOk S fpf Res inh g hst)
    (hI : Inv S hst w g) (hI' : Inv S hst' w' g') (hle : GhostLe fpf g g' hst hst')
    (hnew : NewLive F g g' hst')
    (hRn : ∀ s rr, F.R.find? s = some rr → rr ∈ fpf ∧ ∀ r ∈ Res, Disj r rr)
    (hRs : ResOk S Res) : ProtOk S fpf Res inh g' hst' where
  inh_lo := hP.inh_lo
  inh_fp := hP.inh_fp
  inh_spills := hP.inh_spills
  inh_live x hx b hb := by
    by_cases hg : g.live b
    · rw [hle.rg (hI.live_lt b hg)]; exact hP.inh_live x hx b hg
    · rcases hnew b hb hg with hh | ⟨s, rr, hs, hw⟩
      · exact heap_disj hI' hh (fun hs' => (hP.inh_lo x hx).2 hs')
      · have := hP.inh_fp x hx rr (hRn s rr hs).1
        have hd : Disj (x, x + 32) rr := by unfold Disj; simp only; omega
        exact hd.of_sub hw
  res_live r hr b hb := by
    by_cases hg : g.live b
    · rw [hle.rg (hI.live_lt b hg)]; exact hP.res_live r hr b hg
    · rcases hnew b hb hg with hh | ⟨s, rr, hs, hw⟩
      · exact heap_disj hI' hh (hRs.lo r hr).2
      · exact ((hRn s rr hs).2 r hr).of_sub hw

/-- The caller's protection after a call, from the ghost the callee returns, shrunk. -/
theorem protOk_ret {S : SecFacts} {fpf Res : List Range} {inh : List Nat} {g g₂ : Ghost}
    {hst hst' : H.State} {w' : World} (hP : ProtOk S fpf Res inh g hst) (hI₂ : Inv S hst' w' g₂)
    (hle : GhostLe fpf g g₂ hst hst')
    (hsh : ∀ b, g₂.live b → g₂.heap b ∨ (b < hst.blocks.size ∧ g.live b))
    (hRs : ResOk S Res) : ProtOk S fpf Res inh g₂ hst' where
  inh_lo := hP.inh_lo
  inh_fp := hP.inh_fp
  inh_spills := hP.inh_spills
  inh_live x hx b hb := by
    rcases hsh b hb with hh | ⟨hlt, hg⟩
    · exact heap_disj hI₂ hh (fun hs' => (hP.inh_lo x hx).2 hs')
    · rw [hle.rg hlt]; exact hP.inh_live x hx b hg
  res_live r hr b hb := by
    rcases hsh b hb with hh | ⟨hlt, hg⟩
    · exact heap_disj hI₂ hh (hRs.lo r hr).2
    · rw [hle.rg hlt]; exact hP.res_live r hr b hg

end Fe.Sonatina.Stage3.Place
