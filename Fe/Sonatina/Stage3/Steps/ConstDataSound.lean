import Fe.Sonatina.Stage3.Steps.ConstDataCheck

/-!
# Soundness of the `const_data` checker (`s3/constdata`, stage 3)

`checkSec_sound`: a section pair `checkSec` accepts refines, in an execution environment whose code is `code ++ tail` (the code the output
section's `GlobalsRead` is about), at the entry.  `check_sound`: both sections of an object, the runtime on exactly `rc`, the
constructor on `ic ++ args`.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

section sound

variable {zf : Bool} {S S' : HSection}

/-- A blob is a `$` symbol the input has no global of. -/
theorem blob_facts (F : SecFacts zf S S') :
    ∀ n ∈ (secCx zf S S').blobs, n.startsWith "$" = true ∧ n ∉ S.module.globals.map (·.name) := by
  intro n hn
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
  refine ⟨(checkAdded_ok F.added b hb).1, fun hg => ?_⟩
  exact (List.nodup_append.mp F.nodupGlobals).2.2 b.name hg b.name (List.mem_map_of_mem hb) rfl

/-- No function of the input reads the symbol of a blob. -/
theorem sym_not_blob (F : SecFacts zf S S') {f : HFunc} (hf : f ∈ S.module.funcs) :
    ∀ blk ∈ f.blocks, ∀ s ∈ blk.body, ∀ n, (s.inst = .base (.symAddr n) ∨ s.inst = .base (.symSize n)) →
      n ∉ (secCx zf S S').blobs := by
  intro blk hb s hs n hn hnb
  have h0 := F.scan
  unfold undeclaredSym at h0
  have h1 := (List.findSome?_eq_none_iff.mp h0) f hf
  have h2 := (List.findSome?_eq_none_iff.mp h1) blk hb
  have h3 := (List.findSome?_eq_none_iff.mp h2) s hs
  obtain ⟨hst, hng⟩ := blob_facts F n hnb
  have hnone : ¬ S.module.globals.any (·.name == n) = true := by
    simp only [List.any_eq_true, beq_iff_eq]
    exact fun ⟨gl, hgl, hn'⟩ => hng (hn' ▸ List.mem_map_of_mem hgl)
  rcases hn with hn | hn <;> rw [hn] at h3 <;> simp [hst, hnone] at h3


theorem lookup_filter {α β : Type} [BEq α] [LawfulBEq α] (p : α × β → Bool) (k : α) (hp : ∀ e, e.1 = k → p e = true) :
    ∀ l : List (α × β), (l.filter p).lookup k = l.lookup k
  | [] => rfl
  | (a, b) :: l => by
    by_cases hk : a = k
    · subst hk
      simp [List.filter_cons, hp (a, b) rfl, List.lookup]
    · have hne : (k == a) = false := by simp [Ne.symm hk]
      cases hpe : p (a, b)
      · simp [List.filter_cons, hpe, List.lookup, hne, lookup_filter p k hp l]
      · simp [List.filter_cons, hpe, List.lookup, hne, lookup_filter p k hp l]

/-- The symbols agree off the blobs. -/
theorem sym_agree (F : SecFacts zf S S') : ∀ n, n ∉ (secCx zf S S').blobs → S'.ctx.symbol n = S.ctx.symbol n := by
  intro n hn
  have hp : ∀ e : String × Nat × Nat, e.1 = n → (fun e : String × Nat × Nat => !((addedOf S S').map (·.name)).contains e.1) e = true := by
    intro e he
    have : n ∉ (addedOf S S').map (·.name) := hn
    simp [he, this]
  show S'.symbols.lookup n = S.symbols.lookup n
  rw [← lookup_filter _ n hp S.symbols, ← lookup_filter _ n hp S'.symbols, F.syms]

theorem find_name_of_nodup : ∀ (l : List HGlobal), (l.map (·.name)).Nodup → ∀ {gl : HGlobal}, gl ∈ l →
    l.find? (·.name == gl.name) = some gl
  | [], _, gl, h => by cases h
  | g :: gs, hnd, gl, hgl => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hg : g = gl
    · subst hg
      simp
    · rcases List.mem_cons.mp hgl with h | h
      · exact absurd h.symm hg
      · have hne : g.name ≠ gl.name := fun hh => hnd.1 (hh ▸ List.mem_map_of_mem h)
        simp [List.find?_cons, hne, find_name_of_nodup gs hnd.2 h]

theorem find_global (hnd : (S.module.globals.map (·.name)).Nodup) {gl : HGlobal} (hgl : gl ∈ S.module.globals) :
    S.ctx.global? gl.name = some gl :=
  find_name_of_nodup _ hnd hgl

theorem sec_good (F : SecFacts zf S S') : SecGood S'.ctx S.ctx (secCx zf S S') where
  structs := F.structs
  cxStructs := rfl
  cxGlobals := rfl
  blob := by
    intro g bn hl
    have hmem := mem_of_lookup hl
    unfold secCx blobMapOf at hmem
    simp only at hmem
    obtain ⟨gl, hgl, hdo⟩ := List.mem_filterMap.mp hmem
    cases hw : encodeConstWords S.module.structs sizeFuel gl.ty gl.init with
    | none => rw [hw] at hdo; cases hdo
    | some w =>
    rw [hw] at hdo
    change ((addedOf S S').find? (fun b => (encodeGlobal S'.module.structs b.ty b.init).map (·.data.toList) == some w)).bind
      (fun b => some (gl.name, b.name)) = some (g, bn) at hdo
    cases hf : (addedOf S S').find? (fun b => (encodeGlobal S'.module.structs b.ty b.init).map (·.data.toList) == some w) with
    | none => rw [hf] at hdo; cases hdo
    | some bl =>
    rw [hf] at hdo
    change some (gl.name, bl.name) = some (g, bn) at hdo
    simp only [Option.some.injEq, Prod.mk.injEq] at hdo
    obtain ⟨rfl, rfl⟩ := hdo
    have hbl : bl ∈ addedOf S S' := List.mem_of_find?_eq_some hf
    obtain ⟨-, n, off, bs, hty, hsymb, henc, hsz, hlt⟩ := checkAdded_ok F.added bl hbl
    have hpred := List.find?_some hf
    simp only [henc, Option.map_some, beq_iff_eq, Option.some.injEq] at hpred
    refine ⟨gl, bl, off, n, bs, find_global (S := S) (List.nodup_append.mp F.nodupGlobals).1 hgl, ?_, rfl, hsymb, hlt,
      henc, hsz, ?_⟩
    · exact List.mem_of_mem_drop hbl
    · rw [hpred]; exact hw
  blobSym := by
    intro b hb
    obtain ⟨bl, hbl, rfl⟩ := List.mem_map.mp hb
    obtain ⟨-, n, off, bs, -, hsymb, -, -, hlt⟩ := checkAdded_ok F.added bl hbl
    exact ⟨off, n, hsymb, hlt⟩

/-- What a function the pass left alone has, for the simulation. -/
theorem unchanged_facts (F : SecFacts zf S S') {f : HFunc} (hf : f ∈ S.module.funcs) (hc : hasConst f = false)
    (hcr : callsRefFn (secCx zf S S') f = false) :
    (∀ blk ∈ f.blocks, ∀ s ∈ blk.body, s.inst.isConst = false) ∧
    (∀ blk ∈ f.blocks, ∀ s ∈ blk.body, ∀ g' as, s.inst = .base (.call g' as) → ∀ ps,
      (secCx zf S S').calleeParams g' = some ps → ps.any hasRef = false) ∧
    (f.params.map (·.2)).any hasRef = false := by
  unfold hasConst at hc
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hc
  refine ⟨fun blk hb s hs => ?_, fun blk hb s hs g' as hi ps hps => ?_, ?_⟩
  · have := hc.2 blk hb
    simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at this
    exact (this.2 s hs).2
  · unfold callsRefFn at hcr
    simp only [List.any_eq_false, Bool.not_eq_true] at hcr
    have := hcr blk hb s hs
    rw [hi] at this
    simp only [hps] at this
    exact this
  · simp only [List.any_eq_false, List.mem_map] at hc ⊢
    rintro T ⟨p, hp, rfl⟩
    simpa using hc.1.1 p hp


theorem secCheck_of_checkSec (hc : checkSec zf S S' = true) : secCheck zf S S' = .ok () := by
  unfold checkSec whySec at hc
  split at hc
  · next h => exact h
  · simp at hc

/-- A section pair the checker accepts refines, for the calls whose code is the output's `code` and what follows it, at the entry. -/
theorem checkSec_sound {code : ByteArray} (hc : checkSec zf S S' = true) (hgr : S'.GlobalsRead code) :
    H.SecRefinesIf (fun I => (∃ tail, I.code = code ++ tail) ∧ (zf = true → I.code.size < 2 ^ 256)) S S' := by
  have F := secCheck_spec (secCheck_of_checkSec hc)
  have SG := sec_good F
  have hsym := sym_agree F
  have hcp : ∀ g, (secCx zf S S').calleeParams g = (S.module.func? g).map (·.params.map (·.2)) := fun g => by
    show (S.module.funcN g).map _ = _
    rw [HModule.funcN_eq]
  refine secRefinesIfH_of_convE (R := fun I _ => Rel2.injW S'.ctx S.ctx I)
    (K := fun I _ => kOf S'.ctx S.ctx I (secCx zf S S').calleeParams) rfl rfl (fun _ _ _ => InjW.empty) ?_ ?_ F.entry ?_
  · intro I hQ w
    rw [kOf_id (fun ps hps => ?_)]
    · exact ⟨.nil, StRelW.init w⟩
    · rw [hcp] at hps
      cases hf : S.module.func? S.entry with
      | none => rw [hf] at hps; cases hps
      | some f =>
        rw [hf] at hps
        simp only [Option.map_some, Option.some.injEq] at hps
        have hnil : f.params = [] := List.isEmpty_iff.mp (F.entryParams f (by rw [HModule.funcN_eq]; exact hf))
        subst hps
        rw [hnil]
        rfl
  · intro I hQ out out₀ h
    obtain rfl : out = out₀ := h
    exact H.OutRefines.refl _
  · intro g f' hg
    right
    obtain ⟨f, hfind, hmem⟩ := find_zip (fun f : HFunc => f.name) (k := g) S.module.funcs S'.module.funcs F.names.symm hg
    refine ⟨f, hfind, fun I hQ => ?_⟩
    have hfS : f ∈ S.module.funcs := List.mem_of_find?_eq_some hfind
    rcases checkFuncs_ok F.funcs (f, f') hmem with ⟨hff, hconst, hcr⟩ | ⟨hne, hcf⟩
    · have hff : f' = f := hff
      rw [hff]
      obtain ⟨h1, h2, h3⟩ := unchanged_facts F hfS hconst hcr
      refine FuncSimConv.toE (funcSim_unchanged (S' := S') (c := S.ctx) (blobs := (secCx zf S S').blobs) F.structs hsym h1 (sym_not_blob F hfS) h2 ?_ _)
      intro ps hps
      have hfind' : S.module.func? g = some f := hfind
      rw [hcp, hfind'] at hps
      simp only [Option.map_some, Option.some.injEq] at hps
      subst hps
      exact h3
    · obtain ⟨-, S₁, FF⟩ := checkFunc_ok (sym_not_blob F hfS) hcf
      obtain ⟨⟨tail, hI⟩, hz⟩ := hQ
      exact funcSim_changed (S' := S') FF (by rw [show (fxOf (secCx zf S S') f).cx = secCx zf S S' from rfl, hcp, show S.module.func? g = some f from hfind]; rfl)
        SG ⟨code, tail, hgr, hI⟩ hz hsym _

end sound

/-- Both sections of an object the checker accepts: the runtime on `rc` and what follows it, in a code shorter than `2 ^ 256`
    bytes (the zero fill reads zeros past the code's end), the constructor on `ic` and what follows it. -/
theorem check_sound {h h' : H.Object} {rc ic : ByteArray} (hc : check h h' = true)
    (hgr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    H.ObjRefinesIf (fun I => (∃ tail, I.code = rc ++ tail) ∧ I.code.size < 2 ^ 256) (fun I => ∃ args, I.code = ic ++ args)
      h h' := by
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  refine ⟨(checkSec_sound hc.2 hgr.1).mono (fun I hI => ⟨hI.1, fun _ => hI.2⟩), fun args I w out hQ hd => ?_⟩
  obtain ⟨tail, hI⟩ := hQ
  exact (checkSec_sound hc.1 hgr.2) I w out ⟨⟨tail, hI⟩, fun h => by simp at h⟩ hd

end Fe.Sonatina.Stage3.Place.ConstData
