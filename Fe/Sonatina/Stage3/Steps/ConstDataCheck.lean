import Fe.Sonatina.Stage3.Steps.ConstDataSec

/-!
# What `checkFunc` establishes of a changed function (`s3/constdata`, stage 3)

`checkFunc_ok`: when `checkFunc cx f f'` accepts, the walk's final state `S` and the pair of functions satisfy `FuncFacts` (and every
block pair of the function `BlockFacts`): the parameters of the output are the input's, `constref` ones `i256`; the walk's tables are `Final`;
the phis and terminators are the input's with the renaming; the output defines none of the ids the pass removed.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

theorem org0_mem {f : HFunc} {p : Nat} {o : COrigin} (h : (p, o) ∈ org0Of f) :
    ∃ t, (p, Ty.constRef t) ∈ f.params ∧ o = ⟨.param p, t, [], 0, [], .ok ⟨none, 0, [(p, 1)]⟩⟩ := by
  unfold org0Of at h
  obtain ⟨⟨p', T⟩, hp, ho⟩ := List.mem_filterMap.mp h
  cases T with
  | constRef t =>
    simp only [Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨t, hp, rfl⟩
  | _ => simp at ho

theorem lookup_isSome_of_key {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α}, k ∈ l.map (·.1) → (l.lookup k).isSome = true
  | [], k, h => by simp at h
  | (a, b) :: l, k, h => by
    by_cases hk : k = a
    · subst hk
      simp [List.lookup]
    · have hne : (k == a) = false := by simp [hk]
      simp only [List.map_cons, List.mem_cons] at h
      simp only [List.lookup, hne]
      exact lookup_isSome_of_key (h.resolve_left hk)

/-- The walk's initial state: the parameters that are references, each its own origin. -/
theorem good_init {cx : Cx} {f : HFunc}
    (hcd : ∀ p t, (p, Ty.constRef t) ∈ f.params → Ty.constData cx.structs sizeFuel t = true) :
    Good (fxOf cx f) { org := org0Of f } := by
  have hkey : ∀ x, ((org0Of f).lookup x).isSome = true → ∃ t, (x, Ty.constRef t) ∈ f.params := fun x hx => by
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨t, ht, -⟩ := org0_mem (mem_of_lookup ho)
    exact ⟨t, ht⟩
  have hfresh : ∀ x, (∃ t, (x, Ty.constRef t) ∈ f.params) → (fxOf cx f).fresh x = false := fun x ⟨t, ht⟩ => by
    have : x ∈ f.ids := by
      simp only [H.HFunc.ids, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨(x, Ty.constRef t), ht, rfl⟩)
    show (!f.ids.contains x) = false
    simp [this]
  have hrefs : ∀ x, (∃ t, (x, Ty.constRef t) ∈ f.params) → x ∈ (fxOf cx f).refParams := fun x hx =>
    mem_refParams.mpr hx
  refine ⟨?_, fun k hk => by simp at hk⟩
  exact
    { ownedFresh := fun x hx => by simp [St.ids] at hx
      keysFresh := fun x hx => by
        rcases hx with hx | hx | hx
        · exact hfresh x (hkey x hx)
        · simp at hx
        · simp at hx
      paramsOrg := fun p hp => lookup_isSome_of_key hp
      expStable := fun x o l ho hl => by
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho)
        cases hl
        have := hrefs x ⟨t, ht⟩
        simpa [Lin.stable] using this
      aggStable := fun x ty o l ho _ => by simp at ho
      noDyn := fun x o ho => by
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho)
        rfl
      expOf := fun x o ho => by
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho)
        exact ⟨{}, rfl⟩
      aggNoDyn := fun x ty o ho => by simp at ho
      aggExpOf := fun x ty o ho => by simp at ho
      disjOrg := fun x hx => by simp
      disjSub := fun x hx => by simp at hx
      subTagged := fun k y hk => by simp at hk
      ownedND := List.nodup_nil
      paramsFresh := fun p hp => hfresh p (mem_refParams.mp hp)
      orgData := fun x o ho => by
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho)
        exact hcd x t ht
      rootOk := fun x o ho p hp => by
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho)
        cases hp
        exact hrefs x ⟨t, ht⟩
      keysStmt := fun x hx hnp => by
        rcases hx with hx | hx | hx
        · exact absurd (hrefs x (hkey x hx)) hnp
        · simp at hx
        · simp at hx
      aggData := fun x ty o ho => by simp at ho
      subVar := fun k op hk => by simp at hk }

/-! ## The blocks in the walk's order -/

theorem insertDepth_mem (key : Nat → Nat) (x : HBlock × HBlock) :
    ∀ (acc : List (HBlock × HBlock)) (pr : HBlock × HBlock), pr ∈ byDepth.insertDepth key x acc ↔ pr = x ∨ pr ∈ acc
  | [], pr => by simp [byDepth.insertDepth]
  | y :: ys, pr => by
    unfold byDepth.insertDepth
    split
    · simp
    · simp only [List.mem_cons, insertDepth_mem key x ys pr]
      tauto

theorem byDepth_mem (key : Nat → Nat) :
    ∀ (l acc : List (HBlock × HBlock)) (pr : HBlock × HBlock), pr ∈ byDepth key acc l ↔ pr ∈ acc ∨ pr ∈ l
  | [], acc, pr => by simp [byDepth]
  | x :: rest, acc, pr => by
    unfold byDepth
    rw [byDepth_mem key rest, insertDepth_mem]
    simp only [List.mem_cons]
    tauto

theorem ids_of_zip : ∀ (l l' : List HBlock), l.length = l'.length → ((l.zip l').all fun (b, b') => b.id == b'.id) = true →
    l.map (·.id) = l'.map (·.id)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: l, b' :: l', h, ha => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at ha
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨ha.1, ids_of_zip l l' (by simpa using h) ha.2⟩

/-! ## The ends of the blocks -/

theorem not_erased_var {st : St} {ops : List Operand} (hnv : ∀ x, ops.find? (erasedOp st) = some (.var x) → False) :
    ∀ o ∈ ops, ∀ x, o = .var x → (st.org.lookup x).isNone = true ∧ (st.agg.lookup x).isNone = true := by
  intro o ho x hx
  subst hx
  by_contra hcon
  have hp : erasedOp st (Operand.var x) = true := by
    cases h1 : st.org.lookup x with
    | some _ => simp [erasedOp, h1]
    | none =>
      cases h2 : st.agg.lookup x with
      | some _ => simp [erasedOp, h2]
      | none => exact absurd ⟨by simp [h1], by simp [h2]⟩ hcon
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨Operand.var x, ho, hp⟩)
  have hpo := List.find?_some ho'
  cases o' with
  | imm b n => exact absurd hpo (by simp [erasedOp])
  | var y => exact hnv y ho'

theorem checkEnds_ok {st : St} : ∀ {l : List (HBlock × HBlock)}, checkEnds st l = .ok () → ∀ pr ∈ l,
    pr.2.phis = pr.1.phis.map (mapPhi st.subOp) ∧
    (∀ φ ∈ pr.1.phis, ∀ q ∈ φ.incoming, ∀ x, q.1 = .var x →
      (st.org.lookup x).isNone = true ∧ (st.agg.lookup x).isNone = true) ∧
    pr.2.term = pr.1.term.mapOps st.subOp ∧
    ∀ o ∈ pr.1.term.ops, ∀ x, o = .var x → (st.org.lookup x).isNone = true ∧ (st.agg.lookup x).isNone = true
  | [], _, pr, hpr => by simp at hpr
  | (b, b') :: rest, h, pr, hpr => by
    unfold checkEnds at h
    split at h
    · cases h
    next h1 =>
    split at h
    · cases h
    next hph =>
    split at h
    · cases h
    next h2 =>
    split at h
    · cases h
    next hnv =>
    split at h
    · cases h
    next h3 =>
    rcases List.mem_cons.mp hpr with rfl | hpr
    · refine ⟨by simpa using h2, fun φ hφ q hq x hx => ?_, by simpa using h3, not_erased_var hnv⟩
      have h1 := List.findSome?_eq_none_iff.mp hph φ hφ
      have h2 := List.findSome?_eq_none_iff.mp h1 q hq
      rw [hx] at h2
      dsimp only at h2
      have h2' : ¬ ((st.org.lookup x).isSome || (st.agg.lookup x).isSome) = true := fun hc => by
        have : erasedOp st (Operand.var x) = true := hc
        rw [if_pos this] at h2
        cases h2
      cases ho : st.org.lookup x with
      | some _ => simp [ho] at h2'
      | none =>
        cases ha : st.agg.lookup x with
        | some _ => simp [ha] at h2'
        | none => simp
    · exact checkEnds_ok h pr hpr


/-- An accepted pair of functions: the walk's final state, with the facts the simulation reads. -/
theorem checkFunc_ok {cx : Cx} {f f' : HFunc}
    (hsym : ∀ blk ∈ f.blocks, ∀ s ∈ blk.body, ∀ n, (s.inst = .base (.symAddr n) ∨ s.inst = .base (.symSize n)) →
      n ∉ cx.blobs)
    (h : checkFunc cx f f' = .ok ()) : f'.name = f.name ∧ ∃ S, FuncFacts (fxOf cx f) S f f' := by
  unfold checkFunc at h
  split at h
  · cases h
  next hP =>
  split at h
  · cases h
  next hP' =>
  split at h
  · cases h
  next hname =>
  split at h
  · cases h
  next hrets =>
  split at h
  · cases h
  next hparams =>
  split at h
  · cases h
  next hlen =>
  split at h
  · cases h
  next hcd =>
  split at h
  · cases h
  next hids =>
  dsimp only at h
  split at h
  · cases h
  next st hw =>
  split at h
  · cases h
  next hce =>
  split at h
  · cases h
  next hob =>
  split at h
  · cases h
  next hsc =>
  have hlen' : f.blocks.length = f'.blocks.length := by simpa using hlen
  have hidsEq : f.blocks.map (·.id) = f'.blocks.map (·.id) := ids_of_zip _ _ hlen' (by simpa using hids)
  have hcd' : ∀ p t, (p, Ty.constRef t) ∈ f.params → Ty.constData cx.structs sizeFuel t = true := fun p t ht => by
    have hall : f.params.all (refParamOk cx) = true := by simpa using hcd
    have := List.all_eq_true.mp hall (p, Ty.constRef t) ht
    simpa [refParamOk] using this
  have hdst : ∀ pr ∈ byDepth (domDepth (Steps.domTree f.skel)) [] (f.blocks.zip f'.blocks), ∀ s ∈ pr.1.body, ∀ d ∈ s.dsts,
      DstOk (fxOf cx f) d.1 := by
    intro pr hpr s hs d hd
    have hpr' : pr ∈ f.blocks.zip f'.blocks := by
      rcases (byDepth_mem _ _ _ pr).mp hpr with h0 | h0
      · simp at h0
      · exact h0
    have hb : pr.1 ∈ f.blocks := (List.of_mem_zip hpr').1
    refine ⟨?_, pr.1, hb, s, hs, d, hd, rfl⟩
    have : d.1 ∈ f.ids := (HFunc.blockIn hb).dsts s hs d hd
    show (!f.ids.contains d.1) = false
    simp [this]
  obtain ⟨hgS, hext0, hpairs⟩ := walkBlocks_spec _ _ _ hw (good_init hcd') hdst
  have hnot : ∀ x, st.erased x → outputBinds f' x = false := by
    intro x hx
    have hnone := List.find?_eq_none.mp hob
    have hmem : x ∈ (st.org.map (·.1)) ++ (st.sub.map (·.1)) ++ (st.agg.map (·.1)) := by
      rcases hx with hx | hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ (mem_keys_of_lookup (Option.isSome_iff_exists.mp hx).choose_spec))
      · exact List.mem_append_left _ (List.mem_append_right _ (mem_keys_of_lookup (Option.isSome_iff_exists.mp hx).choose_spec))
      · exact List.mem_append_right _ (mem_keys_of_lookup (Option.isSome_iff_exists.mp hx).choose_spec)
    simpa using hnone x hmem
  refine ⟨by simpa using hname, st, ?_⟩
  refine
    { fx_f := rfl
      fresh := fun x => rfl
      refs := rfl
      hP := by simpa using hP
      params := by simpa using hparams
      ids := hidsEq
      final := hgS.final
      org := fun p o ho hp => by
        have hS0 : ((org0Of f).lookup p).isSome = true := lookup_isSome_of_key hp
        obtain ⟨o₀, ho₀⟩ := Option.isSome_iff_exists.mp hS0
        have h1 := hext0.org p o₀ ho₀
        rw [ho] at h1
        obtain rfl := Option.some.inj h1
        obtain ⟨t, ht, rfl⟩ := org0_mem (mem_of_lookup ho₀)
        exact ⟨t, ht, rfl, rfl, rfl⟩
      blocks := fun blk blk' hmem => by
        have hb : blk ∈ f.blocks := (List.of_mem_zip hmem).1
        have hb' : blk' ∈ f'.blocks := (List.of_mem_zip hmem).2
        have hmem' := (byDepth_mem (domDepth (Steps.domTree f.skel)) (f.blocks.zip f'.blocks) [] (blk, blk')).mpr (.inr hmem)
        obtain ⟨st_in, st_out, hgin, hgout, hlin, hxin, hxout, hwalk⟩ := hpairs (blk, blk') hmem'
        obtain ⟨hphis, hphiNo, hterm, htermNo⟩ := checkEnds_ok hce (blk, blk') hmem
        have hfr : ∀ x, x ∈ f.ids → (fxOf cx f).fresh x = false := fun x hx => by
          show (!f.ids.contains x) = false
          simp [hx]
        refine ⟨st_in, st_out,
          { good := hgin, lin := hlin, extIn := hxin, extOut := hxout, walk := hwalk, phis := hphis, term := hterm
            phiFr := fun φ hφ q hq x hx => hfr x ((HFunc.blockIn hb).phiOps φ hφ q hq x (by rw [hx]; simp [Operand.ids]))
            phiNo := hphiNo
            phiDst := fun φ hφ => ⟨hfr _ ((HFunc.blockIn hb).phiDst φ hφ), fun hE => by
              have h0 := hnot φ.dst hE
              have h1 : outputBinds f' φ.dst = true := by
                unfold outputBinds
                refine List.any_eq_true.mpr ⟨blk', hb', ?_⟩
                simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
                left
                rw [show blk'.phis = blk.phis.map (mapPhi st.subOp) from hphis]
                exact ⟨mapPhi st.subOp φ, List.mem_map_of_mem hφ, rfl⟩
              rw [h0] at h1
              cases h1⟩
            termFr := fun o ho x hx => hfr x ((HFunc.blockIn hb).term o ho x (by rw [hx]; simp [Operand.ids]))
            termNo := htermNo
            stmts := fun s hs => ⟨fun d hd => hdst (blk, blk') hmem' s hs d hd,
              fun o ho x hx => hfr x ((HFunc.blockIn hb).ops s hs o ho x (by rw [hx]; simp [Operand.ids])),
              hsym blk hb s hs⟩
            out := fun s' hs' d hd hE => by
              have h0 := hnot d.1 hE
              have h1 : outputBinds f' d.1 = true := by
                unfold outputBinds
                refine List.any_eq_true.mpr ⟨blk', hb', ?_⟩
                simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
                right
                exact ⟨s', hs', d, hd, rfl⟩
              rw [h0] at h1
              cases h1 }⟩ }

end Fe.Sonatina.Stage3.Place.ConstData
