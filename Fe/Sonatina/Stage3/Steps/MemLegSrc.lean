import Fe.Sonatina.Stage3.Steps.MemLegSim

/-!
# Where the leaves of an aggregate come from (`s3/memleg2a`)

`aggSrcs` (`MemLeg.lean`) names, leaf by leaf, where the window of an aggregate reads its leaves.
This file shows what that means for the values: when the aggregate is in scope, every source can be
read (`SrcPre`: the slot sources of the aggregates it is made of, which hold their leaves), and the
values the window reads, whatever the output's operands evaluate to, are related to the leaves of
the aggregate the input has (`aggSrcs_sound`).  The slot sources are the slots of
`extract_value` aggregates (`aggSrcs_ok`).
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-! ## Lists -/

theorem mapM_ok_cons {α β ε : Type} (g : α → Except ε β) (a : α) (as : List α) (bs : List β) :
    (a :: as).mapM g = .ok bs ↔ ∃ b bs', g a = .ok b ∧ as.mapM g = .ok bs' ∧ bs = b :: bs' := by
  rw [List.mapM_cons]
  cases hf : g a with
  | error e =>
    constructor
    · intro h; cases h
    · rintro ⟨b, bs', h1, -⟩; cases h1
  | ok b =>
    cases hr : as.mapM g with
    | error e =>
      constructor
      · intro h; cases h
      · rintro ⟨b₂, bs₂, -, h2, -⟩; cases h2
    | ok bs' =>
      change Except.ok (b :: bs') = Except.ok bs ↔ _
      simp only [Except.ok.injEq]
      constructor
      · intro h; exact ⟨b, bs', rfl, rfl, h.symm⟩
      · rintro ⟨b₂, bs₂, h1, h2, h3⟩
        cases h1; cases h2; exact h3.symm

theorem mapM_flatten_mem {α β ε : Type} (g : α → Except ε (List β)) :
    ∀ (l : List α) (ss : List (List β)) (s : β), l.mapM g = .ok ss → s ∈ ss.flatten →
      ∃ a ∈ l, ∃ sa, g a = .ok sa ∧ s ∈ sa
  | [], ss, s, h, hs => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp at hs
  | a :: l, ss, s, h, hs => by
    obtain ⟨b, bs', hb, hbs, rfl⟩ := (mapM_ok_cons g a l ss).mp h
    simp only [List.flatten_cons, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ⟨a, List.mem_cons_self .., b, hb, hs⟩
    · obtain ⟨a', ha', sa, hsa, hs'⟩ := mapM_flatten_mem g l bs' s hbs hs
      exact ⟨a', List.mem_cons_of_mem _ ha', sa, hsa, hs'⟩

theorem forall₂_append_split {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {us : List β}, List.Forall₂ R (l₁ ++ l₂) us →
      ∃ us₁ us₂, us = us₁ ++ us₂ ∧ List.Forall₂ R l₁ us₁ ∧ List.Forall₂ R l₂ us₂
  | [], l₂, us, h => ⟨[], us, rfl, .nil, h⟩
  | a :: l₁, l₂, us, h => by
    cases h with
    | cons hr hrest =>
      obtain ⟨us₁, us₂, rfl, h1, h2⟩ := forall₂_append_split hrest
      exact ⟨_ :: us₁, us₂, rfl, .cons hr h1, h2⟩

theorem valsRel_of_get {ρ : Inj} : ∀ {us vs : List H.Val}, us.length = vs.length →
    (∀ (i : Nat) (u v : H.Val), us[i]? = some u → vs[i]? = some v → ValRel ρ u v) →
      ValsRel ρ us vs
  | [], [], _, _ => .nil
  | u :: us, v :: vs, hl, h =>
    .cons (h 0 u v rfl rfl) (valsRel_of_get (by simpa using hl) (fun i => h (i + 1)))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem mapM_ok_getElem {α β ε : Type} (g : α → Except ε β) :
    ∀ (l : List α) (bs : List β), l.mapM g = .ok bs →
      bs.length = l.length ∧ ∀ (i : Nat) (b : β), bs[i]? = some b → ∃ a, l[i]? = some a ∧ g a = .ok b
  | [], bs, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | a :: l, bs, h => by
    obtain ⟨b, bs', hb, hbs, rfl⟩ := (mapM_ok_cons g a l bs).mp h
    obtain ⟨hl, hi⟩ := mapM_ok_getElem g l bs' hbs
    refine ⟨by simp [hl], fun i b' hb' => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'
      subst hb'
      exact ⟨a, rfl, hb⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hb' ⊢
      exact hi i b' hb'

/-! ## The leaves of a zero -/

/-- The zero of a value type is the zero of its leaf. -/
theorem zeroOf_value {structs : List (String × List Ty)} {fuel : Nat} {T : Ty} {z : H.Val}
    (hv : Ty.value T = true) (hz : H.Val.zeroOf structs fuel T = some z) : z = zeroLeaf T := by
  cases T with
  | int n =>
    simp only [H.Val.zeroOf] at hz
    by_cases hw : widths.contains n = true
    · rw [ite_eq_left hw] at hz
      simp only [Option.some.injEq] at hz
      rw [← hz]; rfl
    · rw [ite_eq_right hw] at hz; cases hz
  | ptr p =>
    simp only [H.Val.zeroOf, Option.some.injEq] at hz
    rw [← hz]; rfl
  | _ => simp [Ty.value] at hv

theorem replicate_mapM_zero {structs : List (String × List Ty)} {fuel : Nat} {elem : Ty}
    {ze : H.Val} (hq : H.Val.zeroOf structs fuel elem = some ze) :
    ∀ k : Nat, (List.replicate k elem).mapM (H.Val.zeroOf structs fuel) =
      some (List.replicate k ze)
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.mapM_cons, hq, replicate_mapM_zero hq k]
    rfl

/-- The zero of an aggregate type is the aggregate of the zeros of its fields (an object reference
    is no aggregate: its zero is the word `0`). -/
theorem zeroOf_agg {structs : List (String × List Ty)} {fuel : Nat} {T : Ty} {z : H.Val}
    (hv : Ty.value T = false) (hT : ∀ t, T ≠ .objRef t)
    (hz : H.Val.zeroOf structs (fuel + 1) T = some z) :
    ∃ fs zs, T.fieldTys structs = some fs ∧ fs.mapM (H.Val.zeroOf structs fuel) = some zs ∧
      z = .agg zs := by
  cases T with
  | int n =>
    simp only [H.Val.zeroOf] at hz
    have hw : widths.contains n = false := by simpa [Ty.value] using hv
    rw [hw] at hz
    simp at hz
  | ptr p => simp [Ty.value] at hv
  | struct name =>
    simp only [H.Val.zeroOf] at hz
    obtain ⟨y, hy⟩ : ∃ y, structs.lookup name = y := ⟨_, rfl⟩
    rw [hy] at hz
    rcases y with _ | tys
    · simp at hz
    simp only [Bind.bind, Option.bind, Pure.pure] at hz
    obtain ⟨q, hq⟩ : ∃ q, tys.mapM (fun t => H.Val.zeroOf structs fuel t) = q := ⟨_, rfl⟩
    rw [hq] at hz
    rcases q with _ | zs
    · simp at hz
    simp only [Option.some.injEq] at hz
    exact ⟨tys, zs, hy, hq, hz.symm⟩
  | array elem len =>
    simp only [H.Val.zeroOf] at hz
    obtain ⟨q, hq⟩ : ∃ q, H.Val.zeroOf structs fuel elem = q := ⟨_, rfl⟩
    rw [hq] at hz
    rcases q with _ | ze
    · simp at hz
    simp at hz
    exact ⟨List.replicate len elem, List.replicate len ze, rfl, replicate_mapM_zero hq len,
      hz.symm⟩
  | objRef t => exact absurd rfl (hT t)
  | _ => simp [H.Val.zeroOf] at hz

/-- The leaves of the zeros of the fields are the zeros of the fields' leaves. -/
theorem zeroEach_leaves (structs : List (String × List Ty)) (fuel : Nat)
    (ih : ∀ (T : Ty) (z : H.Val) (lvs : List Leaf), H.Val.zeroOf structs fuel T = some z →
      aggLeaves structs fuel T = some lvs → z.leaves = lvs.map (fun l => zeroLeaf l.ty)) :
    ∀ (fs : List Ty) (zs : List H.Val) (n : Nat) (lss : List (List Leaf)),
      fs.mapM (H.Val.zeroOf structs fuel) = some zs →
      ((fs.zipIdx n).mapM fun (F, i) =>
        (aggLeaves structs fuel F).map fun (ls : List Leaf) =>
          ls.map (fun (l : Leaf) => Leaf.mk (i :: l.path) l.ty)) = some lss →
      H.Val.leavesAll zs = lss.flatten.map (fun l => zeroLeaf l.ty)
  | [], zs, n, lss, hz, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hz
    subst hz
    simp only [List.zipIdx_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    simp [H.Val.leavesAll]
  | F :: fs, zs, n, lss, hz, hm => by
    obtain ⟨z₀, zs₁, hz₀, hzs, rfl⟩ := (mapM_cons_some _ _ _ _).mp hz
    rw [List.zipIdx_cons] at hm
    obtain ⟨l₁, lss₂, hl, hr, rfl⟩ := (mapM_cons_some _ _ _ _).mp hm
    obtain ⟨ls₁, hls₁, rfl⟩ := Option.map_eq_some_iff.mp hl
    have h1 := ih F z₀ ls₁ hz₀ hls₁
    have h2 := zeroEach_leaves structs fuel ih fs zs₁ (n + 1) lss₂ hzs hr
    simp only [H.Val.leavesAll, List.flatten_cons, List.map_append]
    rw [h1, h2]
    simp [List.map_map, Function.comp_def]

/-- The leaves of the zero of a type are the zeros of the leaves of its layout. -/
theorem zeroOf_leaves_eq (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (T : Ty) (z : H.Val) (lvs : List Leaf),
      H.Val.zeroOf structs fuel T = some z → aggLeaves structs fuel T = some lvs →
      z.leaves = lvs.map (fun l => zeroLeaf l.ty) := by
  intro fuel
  induction fuel with
  | zero =>
    intro T z lvs hz hl
    by_cases hv : Ty.value T = true
    · rw [aggLeaves_value hv] at hl
      cases hl
      rw [zeroOf_value hv hz]
      simp [H.Val.leaves_scalar (zeroLeaf_scalar _)]
    · exfalso
      obtain ⟨fuel', fs, lss, hfuel, -⟩ := aggLeaves_agg hl (by simpa using hv)
      omega
  | succ n ih =>
    intro T z lvs hz hl
    by_cases hv : Ty.value T = true
    · rw [aggLeaves_value hv] at hl
      cases hl
      rw [zeroOf_value hv hz]
      simp [H.Val.leaves_scalar (zeroLeaf_scalar _)]
    · have hv' : Ty.value T = false := by simpa using hv
      obtain ⟨fuel', fs, lss, hfuel, hft, hm, rfl⟩ := aggLeaves_agg hl hv'
      have hn : fuel' = n := by omega
      subst hn
      obtain ⟨fs₂, zs, hft₂, hzs, rfl⟩ :=
        zeroOf_agg hv' (fun t h => by rw [h] at hft; simp [Ty.fieldTys] at hft) hz
      rw [hft] at hft₂
      cases hft₂
      rw [H.Val.leaves_agg]
      exact zeroEach_leaves structs fuel' (fun T z lvs hz hl => ih T z lvs hz hl) fs zs 0 lss hzs hm


/-! ## Inverting `aggSrcs` -/

section inv

variable {structs : List (String × List Ty)} {decls : List (Nat × Ty)} {D : List (Nat × AggDef)}
  {m : LegMap} {snap : Bool}

theorem fieldSrcs_inv {rec : Nat → Ty → Except String (List LeafSrc)} {arg : AggArg} {G : Ty}
    {ss : List LeafSrc} (h : fieldSrcs structs decls rec arg G = .ok ss) :
    (∃ zT, arg = .zero zT ∧ zT = G ∧ Ty.value zT = false ∧ Ty.hType structs sizeFuel zT = true ∧
      ((aggLeaves structs sizeFuel zT = some [] ∧ ss = []) ∨
        ∃ l ls, aggLeaves structs sizeFuel zT = some (l :: ls) ∧
          ss = .zeroHead (ls.length + 1) l.ty :: ls.map fun l' => .zeroTail l'.ty)) ∨
    (∃ o, arg = .op o ∧ Ty.value G = true ∧ argOk structs decls G o = true ∧ ss = [.op o]) ∨
    (∃ y, arg = .op (.var y) ∧ Ty.value G = false ∧ decls.lookup y = some G ∧ rec y G = .ok ss) := by
  cases arg with
  | zero zT =>
    left
    simp only [fieldSrcs] at h
    by_cases hc : (decide (zT = G) && !Ty.value zT && Ty.hType structs sizeFuel zT) = true
    · rw [ite_eq_left hc] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      obtain ⟨y, hy⟩ : ∃ y, aggLeaves structs sizeFuel zT = y := ⟨_, rfl⟩
      rw [hy] at h
      rcases y with _ | _ | ⟨l, ls⟩
      · simp at h
      · simp only [Except.ok.injEq] at h
        exact ⟨zT, rfl, h1, h2, h3, .inl ⟨hy, h.symm⟩⟩
      · simp only at h
        by_cases hs : (sizeOf structs sizeFuel zT == some (32 * (ls.length + 1)) &&
            decide (32 * (ls.length + 1) < 2 ^ 256)) = true
        · rw [ite_eq_left hs] at h
          simp only [Except.ok.injEq] at h
          exact ⟨zT, rfl, h1, h2, h3, .inr ⟨l, ls, hy, h.symm⟩⟩
        · rw [ite_eq_right hs] at h; cases h
    · rw [ite_eq_right hc] at h
      cases h
  | op o =>
    right
    simp only [fieldSrcs] at h
    by_cases hv : Ty.value G = true
    · rw [ite_eq_left hv] at h
      by_cases ha : argOk structs decls G o = true
      · rw [ite_eq_left ha] at h
        simp only [Except.ok.injEq] at h
        exact .inl ⟨o, rfl, hv, ha, h.symm⟩
      · rw [ite_eq_right ha] at h
        cases h
    · rw [ite_eq_right hv] at h
      cases o with
      | var y =>
        simp only at h
        by_cases hl : decls.lookup y = some G
        · rw [ite_eq_left hl] at h
          exact .inr ⟨y, rfl, by simpa using hv, hl, h⟩
        · rw [ite_eq_right hl] at h
          cases h
      | imm b n => simp at h

theorem aggSrcs_lookup {fuel x : Nat} {F : Ty} {srcs : List LeafSrc}
    (h : aggSrcs structs decls D m snap fuel x F = .ok srcs) : ∃ dd, D.lookup x = some dd := by
  cases fuel with
  | zero => simp [aggSrcs] at h
  | succ fuel =>
    simp only [aggSrcs] at h
    rcases hD : D.lookup x with _ | dd
    · rw [hD] at h; simp at h
    · exact ⟨dd, rfl⟩

theorem aggSrcs_make_inv {fuel x : Nat} {F : Ty} {srcs : List LeafSrc} {T : Ty}
    {args : List AggArg} (h : aggSrcs structs decls D m snap (fuel + 1) x F = .ok srcs)
    (hD : D.lookup x = some (.make T args)) :
    T = F ∧ Ty.hType structs sizeFuel T = true ∧ ∃ fs ss, T.fieldTys structs = some fs ∧
      args.length = fs.length ∧
      (args.zip fs).mapM (fun p : AggArg × Ty =>
        fieldSrcs structs decls (fun y G => aggSrcs structs decls D m snap fuel y G) p.1 p.2) =
        .ok ss ∧ srcs = ss.flatten := by
  simp only [aggSrcs, hD] at h
  by_cases h1 : T ≠ F
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : (!Ty.hType structs sizeFuel T) = true
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  obtain ⟨x₁, hf⟩ : ∃ x₁, T.fieldTys structs = x₁ := ⟨_, rfl⟩
  rw [hf] at h
  rcases x₁ with _ | fs
  · simp at h
  simp only at h
  by_cases h3 : args.length ≠ fs.length
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  obtain ⟨y, hy⟩ : ∃ y, (args.zip fs).mapM (fun p : AggArg × Ty =>
      fieldSrcs structs decls (fun y G => aggSrcs structs decls D m snap fuel y G) p.1 p.2) = y :=
    ⟨_, rfl⟩
  rw [hy] at h
  rcases y with e | ss
  · simp [Except.map] at h
  simp only [Except.map, Except.ok.injEq] at h
  exact ⟨by simpa using h1, by simpa using h2, fs, ss, hf, by simpa using h3, hy, h.symm⟩

theorem snapSrcs_inv {pairs : Option (List (Nat × Nat))} {fl cnt : Nat} {srcs : List LeafSrc}
    (h : snapSrcs pairs fl cnt = .ok srcs) :
    ∃ ps, pairs = some ps ∧ srcs.length = cnt ∧
      ∀ i s, srcs[i]? = some s → ∃ l, s = .snap l ∧ ps.lookup (fl + i) = some l := by
  cases pairs with
  | none => simp [snapSrcs] at h
  | some ps =>
    simp only [snapSrcs] at h
    obtain ⟨hlen, hi⟩ := mapM_ok_getElem _ _ srcs h
    refine ⟨ps, rfl, by simpa using hlen, fun i s hs => ?_⟩
    obtain ⟨a, ha, hg⟩ := hi i s hs
    obtain ⟨hlt, hai⟩ := List.getElem?_eq_some_iff.mp ha
    obtain rfl : i = a := by simpa using hai
    rcases hl : ps.lookup (fl + i) with _ | l
    · rw [hl] at hg
      cases hg
    · rw [hl] at hg
      cases hg
      exact ⟨l, rfl, rfl⟩

theorem slotSrcs_inv {x : Nat} {T : Ty} {srcs : List LeafSrc}
    (h : slotSrcs structs m x T = .ok srcs) :
    ∃ sl ls, m.slotOf.lookup x = some sl ∧ m.slots.lookup sl = some T ∧
      aggLayout structs T = some ls ∧ srcs = (ls.zipIdx).map fun (l, k) => LeafSrc.slot sl T k l := by
  simp only [slotSrcs] at h
  obtain ⟨z, hso⟩ : ∃ z, m.slotOf.lookup x = z := ⟨_, rfl⟩
  rw [hso] at h
  rcases z with _ | sl
  · simp at h
  simp only at h
  by_cases h2 : m.slots.lookup sl ≠ some T
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  obtain ⟨l, hl⟩ : ∃ l, aggLayout structs T = l := ⟨_, rfl⟩
  rw [hl] at h
  rcases l with _ | ls
  · simp at h
  simp only [Except.ok.injEq] at h
  exact ⟨sl, ls, hso, by simpa using h2, hl, h.symm⟩

/-- An aggregate that is read out of a loaded aggregate, `mload` or `extract_value` of one, has
    sources: those of its slot if it has one (and they are not asked to be the snapshot's), else the
    loads of its leaves. -/
theorem aggSrcs_view_inv {fuel x : Nat} {F T : Ty} {srcs : List LeafSrc}
    (h : aggSrcs structs decls D m snap (fuel + 1) x F = .ok srcs)
    (hD : (∃ s' j', D.lookup x = some (.ext T s' j')) ∨ ∃ a, D.lookup x = some (.load T a)) :
    T = F ∧
      ((∃ sl ls, m.slotOf.lookup x = some sl ∧ m.slots.lookup sl = some T ∧
          aggLayout structs T = some ls ∧
          srcs = (ls.zipIdx).map fun (l, k) => LeafSrc.slot sl T k l) ∨
        (∃ r fl cnt, projView structs D sizeFuel x = some (r, fl, cnt) ∧
          snapSrcs (m.snaps.lookup r) fl cnt = .ok srcs)) := by
  simp only [aggSrcs] at h
  rcases hD with ⟨s', j', hD⟩ | ⟨a, hD⟩ <;> rw [hD] at h <;> simp only at h <;>
  · by_cases h1 : T ≠ F
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    refine ⟨by simpa using h1, ?_⟩
    obtain ⟨z, hso⟩ : ∃ z, readSlot structs D m snap x = z := ⟨_, rfl⟩
    rw [hso] at h
    rcases z with _ | sl
    · right
      obtain ⟨pv, hpv⟩ : ∃ pv, projView structs D sizeFuel x = pv := ⟨_, rfl⟩
      rw [hpv] at h
      rcases pv with _ | ⟨r, fl, cnt⟩
      · simp at h
      · exact ⟨r, fl, cnt, hpv, h⟩
    · left
      simp only at h
      exact slotSrcs_inv h

theorem aggSrcs_phi_inv {fuel x : Nat} {F T : Ty} {srcs : List LeafSrc}
    (h : aggSrcs structs decls D m snap (fuel + 1) x F = .ok srcs)
    (hD : D.lookup x = some (.phi T)) :
    T = F ∧ ∃ sl ls, m.slotOf.lookup x = some sl ∧ m.slots.lookup sl = some T ∧
      aggLayout structs T = some ls ∧
      srcs = (ls.zipIdx).map fun (l, k) => LeafSrc.slot sl T k l := by
  simp only [aggSrcs, hD] at h
  by_cases h1 : T ≠ F
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  exact ⟨by simpa using h1, slotSrcs_inv h⟩

theorem LegMap.snap_mem {m : LegMap} {r j l : Nat} {ps : List (Nat × Nat)}
    (hps : m.snaps.lookup r = some ps) (hl : ps.lookup j = some l) : l ∈ m.snapIds :=
  List.mem_flatMap.mpr ⟨(r, ps), Steps.mem_of_lookup hps,
    List.mem_map.mpr ⟨(j, l), S11a.lookup_mem hl, rfl⟩⟩

/-- The sources of a view of a loaded aggregate, of an aggregate with a slot, are well-formed and
    read the slot or the snapshot loads. -/
theorem srcs_view_ok {ids : List Nat} {x : Nat} {d : AggDef} {T : Ty} {srcs : List LeafSrc}
    (hD : D.lookup x = some d) (hnm : ∀ T args, d ≠ .make T args) (hdT : d.ty = T)
    (hcase : (∃ sl ls, m.slotOf.lookup x = some sl ∧ m.slots.lookup sl = some T ∧
          aggLayout structs T = some ls ∧
          srcs = (ls.zipIdx).map fun (l, k) => LeafSrc.slot sl T k l) ∨
        (∃ r fl cnt, projView structs D sizeFuel x = some (r, fl, cnt) ∧
          snapSrcs (m.snaps.lookup r) fl cnt = .ok srcs)) :
    ∀ s ∈ srcs, s.Ok structs ∧ (∀ o, s = .op o → ∀ y ∈ o.ids, y ∈ ids) ∧
      (∀ sl sT k leaf, s = .slot sl sT k leaf → ∃ y d, D.lookup y = some d ∧
        (∀ T args, d ≠ .make T args) ∧ m.slotOf.lookup y = some sl ∧ m.slots.lookup sl = some sT) ∧
      ∀ l, s = .snap l → l ∈ m.snapIds := by
  intro s hs
  rcases hcase with ⟨sl, ls, hso, hsl, hl, rfl⟩ | ⟨r, fl, cnt, -, hsn⟩
  · simp only [List.mem_map] at hs
    obtain ⟨⟨l, i⟩, hli, rfl⟩ := hs
    have hlk' : ls[i]? = some l := List.mk_mem_zipIdx_iff_getElem?.mp hli
    refine ⟨⟨ls, hl, hlk'⟩, (fun o ho => by cases ho), ?_, (fun l' hh => by cases hh)⟩
    intro sl' sT k' leaf hh
    cases hh
    exact ⟨x, d, hD, hnm, hso, hsl⟩
  · obtain ⟨ps, hps, -, hi⟩ := snapSrcs_inv hsn
    obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨l, rfl, hlk⟩ := hi i s hi'
    exact ⟨trivial, (fun o ho => by cases ho), (fun sl' sT k' leaf hh => by cases hh),
      fun l' hl' => by cases hl'; exact LegMap.snap_mem hps hlk⟩

/-- The sources of an aggregate are well-formed, read operands of the function, read the slots of
    aggregates that are not `agg.make`s, and read loads of the snapshots. -/
theorem aggSrcs_ok {ids : List Nat}
    (hK : ∀ a T args, D.lookup a = some (.make T args) → ∀ o ∈ args.filterMap AggArg.operand?,
      ∀ y ∈ o.ids, y ∈ ids) :
    ∀ (fuel x : Nat) (F : Ty) (srcs : List LeafSrc),
      aggSrcs structs decls D m snap fuel x F = .ok srcs →
      ∀ s ∈ srcs, s.Ok structs ∧ (∀ o, s = .op o → ∀ y ∈ o.ids, y ∈ ids) ∧
        (∀ sl sT k leaf, s = .slot sl sT k leaf → ∃ y d, D.lookup y = some d ∧
          (∀ T args, d ≠ .make T args) ∧ m.slotOf.lookup y = some sl ∧
          m.slots.lookup sl = some sT) ∧
        ∀ l, s = .snap l → l ∈ m.snapIds
  | 0, x, F, srcs, h, s, hs => by simp [aggSrcs] at h
  | fuel + 1, x, F, srcs, h, s, hs => by
    obtain ⟨dd, hD⟩ := aggSrcs_lookup h
    cases dd with
    | make T args =>
      obtain ⟨-, -, fs, ss, -, -, hm, rfl⟩ := aggSrcs_make_inv h hD
      obtain ⟨⟨arg, G⟩, hpm, sa, hsa, hsm⟩ := mapM_flatten_mem _ _ ss s hm hs
      have harg : arg ∈ args := (List.of_mem_zip hpm).1
      rcases fieldSrcs_inv hsa with ⟨zT, -, -, -, -, hz⟩ | ⟨o, rfl, -, -, rfl⟩ |
          ⟨y, -, -, -, hy⟩
      · rcases hz with ⟨-, rfl⟩ | ⟨l, ls, -, rfl⟩
        · simp at hsm
        · have hs0 : s = .zeroHead (ls.length + 1) l.ty ∨ ∃ l' : Leaf, s = .zeroTail l'.ty := by
            rcases List.mem_cons.mp hsm with h | h
            · exact .inl h
            · obtain ⟨l', -, h'⟩ := List.mem_map.mp h
              exact .inr ⟨l', h'.symm⟩
          rcases hs0 with rfl | ⟨l', rfl⟩ <;>
            exact ⟨trivial, (fun o ho => by cases ho), (fun sl sT k leaf hh => by cases hh),
              (fun l'' hh => by cases hh)⟩
      · simp only [List.mem_singleton] at hsm
        subst hsm
        refine ⟨trivial, ?_, ?_, fun l hh => by cases hh⟩
        · intro o' ho' y hy
          cases ho'
          exact hK x T args hD o (List.mem_filterMap.mpr ⟨.op o, harg, rfl⟩) y hy
        · intro sl sT k leaf hh
          cases hh
      · exact aggSrcs_ok hK fuel y G sa hy s hsm
    | ext T s' j' =>
      obtain ⟨-, hcase⟩ := aggSrcs_view_inv h (.inl ⟨s', j', hD⟩)
      exact srcs_view_ok hD (fun T args hh => by cases hh) rfl hcase s hs
    | load T a =>
      obtain ⟨-, hcase⟩ := aggSrcs_view_inv h (.inr ⟨a, hD⟩)
      exact srcs_view_ok hD (fun T args hh => by cases hh) rfl hcase s hs
    | phi T =>
      obtain ⟨-, sl, ls, hso, hsl, hl, rfl⟩ := aggSrcs_phi_inv h hD
      exact srcs_view_ok hD (fun T args hh => by cases hh) rfl (.inl ⟨sl, ls, hso, hsl, hl, rfl⟩)
        s hs

end inv

/-! ## The values of the sources -/

section sound

variable {c : H.Ctx} {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap}
  {geps lds : List Nat} {snap : Bool}

/-- The values of the output's operands are related to the input's. -/
theorem window_vals {keys : List Nat} {w : InjW} {e' e : HEnv} {os : List Operand}
    {vs'' vs : List H.Val} (hk : KeysOps keys os) (he : EnvM keys (m.rn) w.inj e' e)
    (hvs'' : (os.map (renOp (m.rn))).mapM (H.evalOp e') = some vs'')
    (hvs : os.mapM (H.evalOp e) = some vs) : ValsRel w.inj vs'' vs := by
  rw [mapM_agree (H.evalOp e') (H.evalOp (pullEnv keys (m.rn) e'))
    (renOp (m.rn)) os (fun o ho => (evalOp_pull (hk o ho)).symm)] at hvs''
  obtain ⟨vs₂, hvs₂, hr⟩ := mapM_evalOp_rel he.pull os hvs''
  rw [hvs] at hvs₂
  cases hvs₂
  exact ValsRel.ofForall₂ hr

/-- A value of the input's operand and the output's renamed operand, both evaluated. -/
theorem window_val {keys : List Nat} {w : InjW} {e' e : HEnv} {o : Operand} {x' x : H.Val}
    (hk : ∀ y ∈ o.ids, y ∈ keys) (he : EnvM keys (m.rn) w.inj e' e)
    (hx' : H.evalOp e' (renOp (m.rn) o) = some x') (hx : H.evalOp e o = some x) :
    ValRel w.inj x' x := by
  have := window_vals (m := m) (keys := keys) (os := [o]) (vs'' := [x']) (vs := [x])
    (fun o' ho => by rw [List.mem_singleton.mp ho]; exact hk) he (by simp [hx']) (by simp [hx])
  cases this with
  | cons hv _ => exact hv

theorem slotUs_length (hc : c.structs = structs) {T : Ty} {ls : List Leaf} {v : H.Val}
    {us' : List H.Val} {w : InjW} (hlay : aggLayout structs T = some ls)
    (hfit : v.fitsIn c.structs T = true) (hrel : ValsRel w.inj us' v.leaves) :
    us'.length = ls.length := by
  subst hc
  obtain ⟨-, -, hleaves, -⟩ := aggLayout_spec hlay
  rw [← fitsIn_leaves_length hfit hleaves]
  exact (ValsRel.toForall₂ hrel).length_eq

/-- The leaves of a slot are sources: leaf `i` of the layout of `T` is the cells of the `i`-th leaf
    the slot holds, which is a value that fits. -/
theorem slotSrc_at (hc : c.structs = structs) {w : InjW} {e' : HEnv} {st' : H.State}
    (hslots : SlotsOk c.structs m w st' e') {sl : Nat} {T : Ty} {ls : List Leaf} {b'' : Nat}
    {us' : List H.Val} {v : H.Val} (hsl : m.slots.lookup sl = some T)
    (hlay : aggLayout structs T = some ls) (hfit : v.fitsIn c.structs T = true)
    (hep : e'[sl]? = some (.ptr b'' 0)) (hrel : ValsRel w.inj us' v.leaves)
    (hcells : ∀ k (hk : k < us'.length), st'.cellsAt b'' (32 * k) 32 = us'[k].cells)
    {i : Nat} {l : Leaf} (hl : ls[i]? = some l) :
    ∃ u, us'[i]? = some u ∧ SrcAt (m.rn) e' st' (.slot sl T i l) u := by
  have hlen' := slotUs_length hc hlay hfit hrel
  subst hc
  obtain ⟨-, -, hleaves, -, hsize, hlk⟩ := aggLayout_spec hlay
  obtain ⟨hvl, -⟩ := hlk i l hl
  have hlen : v.leaves.length = ls.length := fitsIn_leaves_length hfit hleaves
  have hi : i < ls.length := (List.getElem?_eq_some_iff.mp hl).1
  obtain ⟨u, hu⟩ : ∃ u, us'[i]? = some u :=
    ⟨us'[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨uv, huv⟩ : ∃ uv, v.leaves[i]? = some uv :=
    ⟨v.leaves[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have hrr := ValsRel.getElem?_rel hrel i
  rw [hu, huv] at hrr
  cases hrr with
  | some hr =>
    have hfu : uv.fits l.ty = true := fitsIn_leaves_fits hfit hleaves huv hl
    have hfu' : u.fits l.ty = true := by rw [ValRel.fits_eq hr l.ty]; exact hfu
    obtain ⟨b₁, blk, n, hep₁, hbl, hn, hsz, -, hlt, -⟩ := hslots (sl, T) (Steps.mem_of_lookup hsl)
    have hep₁' : e'[sl]? = some (.ptr b₁ 0) := hep₁
    rw [hep] at hep₁'
    have hb : b'' = b₁ := by simpa using hep₁'
    subst hb
    have hn' : n = 32 * ls.length := by
      have h1 : H.sizeOf c.structs sizeFuel T = some n := hn
      rw [hsize] at h1
      exact (Option.some.inj h1).symm
    have hui : us'[i]'(by omega) = u := by
      have := List.getElem?_eq_some_iff.mp hu
      exact this.2
    have hc' := hcells i (by omega)
    rw [hui] at hc'
    exact ⟨u, hu, .slot hep hbl (by omega) (by omega) hc' hfu' hvl⟩

/-- The values a window reads from the leaves of a slot are the leaves it holds. -/
theorem slotSrcs_eq (hc : c.structs = structs) {w : InjW} {e' : HEnv} {st' : H.State}
    (hslots : SlotsOk c.structs m w st' e') {sl : Nat} {T : Ty} {ls : List Leaf} {b'' : Nat}
    {us' : List H.Val} {v : H.Val} (hsl : m.slots.lookup sl = some T)
    (hlay : aggLayout structs T = some ls) (hfit : v.fitsIn c.structs T = true)
    (hep : e'[sl]? = some (.ptr b'' 0)) (hrel : ValsRel w.inj us' v.leaves)
    (hcells : ∀ k (hk : k < us'.length), st'.cellsAt b'' (32 * k) 32 = us'[k].cells)
    {us : List H.Val}
    (h : List.Forall₂ (SrcAt (m.rn) e' st')
      ((ls.zipIdx).map fun (l, k) => LeafSrc.slot sl T k l) us) : us = us' := by
  have hlen' := slotUs_length hc hlay hfit hrel
  have hl₁ : ls.length = us.length := by simpa using h.length_eq
  apply List.ext_getElem?
  intro i
  by_cases hi : i < ls.length
  · obtain ⟨l, hl⟩ : ∃ l, ls[i]? = some l := ⟨ls[i], List.getElem?_eq_getElem hi⟩
    obtain ⟨u', hu', hsa'⟩ := slotSrc_at hc hslots hsl hlay hfit hep hrel hcells hl
    obtain ⟨u, hu⟩ : ∃ u, us[i]? = some u :=
      ⟨us[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    have hsrc : ((ls.zipIdx).map fun (l, k) => LeafSrc.slot sl T k l)[i]? =
        some (.slot sl T i l) := by
      simp [List.getElem?_zipIdx, hl]
    have hsa := forall₂_getElem? h hsrc hu
    rw [hu, hu', SrcAt.unique hsa hsa']
  · have h1 : us[i]? = none := List.getElem?_eq_none (by omega)
    have h2 : us'[i]? = none := List.getElem?_eq_none (by omega)
    rw [h1, h2]

theorem projView_not_phi {structs : List (String × List Ty)} {D : List (Nat × AggDef)}
    {fuel x r fl cnt : Nat} {d : AggDef} (h : projView structs D fuel x = some (r, fl, cnt))
    (hd : D.lookup x = some d) : ∀ T, d ≠ .phi T := by
  intro T hT
  subst hT
  cases fuel with
  | zero => simp [projView] at h
  | succ fuel => simp [projView, hd] at h

/-- What is in scope where an aggregate is defined is in scope wherever the aggregate is, for any
    aggregate of the table. -/
theorem domAt_trans_agg {f : HFunc} (hP : hPre f = true) {b k ba ka a y : Nat} {dd : AggDef}
    (hreach : (f.dom.reach.find? b).isSome = true) {blk : HBlock} (hb : f.block? b = some blk)
    (hSa : StmtAt f.skel ba ka a) (hlk : (aggDefs f).lookup y = some dd)
    (hy : DomAt f.skel f.dom ba ka y) (ha : DomAt f.skel f.dom b k a) : DomAt f.skel f.dom b k y := by
  by_cases hnp : ∀ T, dd ≠ .phi T
  · obtain ⟨by', ky, hSy⟩ := aggDefs_stmtAt hP hlk hnp
    exact domAt_trans hP hreach hb hSa hSy hy ha
  · obtain ⟨T, rfl⟩ : ∃ T, dd = .phi T := by
      by_contra hh
      exact hnp fun T hT => hh ⟨T, hT⟩
    obtain ⟨pb, hPy⟩ := aggDefs_phiAt hP hlk
    have hU := uniqueDefs_of hP
    have hab : f.dom.Anc ba b := by
      rcases (domAt_stmt hU hSa).mp ha with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [h1]; exact .refl
      · exact h2
    exact (domAt_phi hU hPy).mpr (((domAt_phi hU hPy).mp hy).trans hab)

theorem projView_ext_inv {structs : List (String × List Ty)} {D : List (Nat × AggDef)}
    {fuel x s₀ j r fl cnt : Nat} {τ : Ty} (h : projView structs D (fuel + 1) x = some (r, fl, cnt))
    (hx : D.lookup x = some (.ext τ s₀ j)) :
    ∃ r₀ fl₀ cnt₀ d, projView structs D fuel s₀ = some (r₀, fl₀, cnt₀) ∧ D.lookup s₀ = some d := by
  simp only [projView, hx] at h
  obtain ⟨p₁, hp₁⟩ : ∃ p, projView structs D fuel s₀ = p := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p, D.lookup s₀ = p := ⟨_, rfl⟩
  rw [hp₁, hp₂] at h
  rcases p₁ with _ | ⟨r₀, fl₀, cnt₀⟩
  · simp at h
  rcases p₂ with _ | d
  · simp at h
  exact ⟨r₀, fl₀, cnt₀, d, hp₁, hp₂⟩

/-- A view that is an `extract_value`: the load it reads, in scope, and the slice of the load's
    leaves its value is, given its value and its source's, and what is known of the view's source
    (`ih`, the facts for a shorter view). -/
theorem view_ext_facts (G : Spec structs f f' m geps lds) (hc : c.structs = structs)
    {b k : Nat} {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hinv : Inv c f m w b k e' e st' st) {fuel : Nat}
    (ih : ∀ (s₀ r₀ fl₀ cnt₀ : Nat), projView structs (aggDefs f) fuel s₀ = some (r₀, fl₀, cnt₀) →
      DomAt f.skel f.dom b k s₀ →
      ∃ T addr vr vs, (aggDefs f).lookup r₀ = some (.load T addr) ∧
        DomAt f.skel f.dom b k r₀ ∧ e[r₀]? = some vr ∧ e[s₀]? = some (.agg vs) ∧
        (H.Val.agg vs).leaves.length = cnt₀ ∧
        ∀ i, i < cnt₀ → (H.Val.agg vs).leaves[i]? = vr.leaves[fl₀ + i]?)
    {x s₀ j r fl cnt : Nat} {τ : Ty} (hx₁ : (aggDefs f).lookup x = some (.ext τ s₀ j))
    (hproj : projView structs (aggDefs f) (fuel + 1) x = some (r, fl, cnt))
    {vs fs : List H.Val} (hfit : (H.Val.agg vs).fitsIn c.structs τ = true)
    (hes : e[s₀]? = some (.agg fs)) (hfsj : fs[j]? = some (.agg vs))
    (hdsrc' : DomAt f.skel f.dom b k s₀) :
    ∃ T addr vr, (aggDefs f).lookup r = some (.load T addr) ∧ DomAt f.skel f.dom b k r ∧
      e[r]? = some vr ∧ (H.Val.agg vs).leaves.length = cnt ∧
      ∀ i, i < cnt → (H.Val.agg vs).leaves[i]? = vr.leaves[fl + i]? := by
  simp only [projView] at hproj
  rw [hx₁] at hproj
  simp only at hproj
  obtain ⟨p₁, hp₁⟩ : ∃ p, projView structs (aggDefs f) fuel s₀ = p := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p, (aggDefs f).lookup s₀ = p := ⟨_, rfl⟩
  rw [hp₁, hp₂] at hproj
  rcases p₁ with _ | ⟨r₀, fl₀, cnt₀⟩
  · simp at hproj
  rcases p₂ with _ | d
  · simp at hproj
  simp only at hproj
  obtain ⟨q1, hq1⟩ : ∃ q, fieldOffset structs d.ty j = q := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q, aggLayout structs τ = q := ⟨_, rfl⟩
  rw [hq1, hq2] at hproj
  rcases q1 with _ | off
  · simp at hproj
  rcases q2 with _ | ls
  · simp at hproj
  simp only [Option.some.injEq, Prod.mk.injEq] at hproj
  obtain ⟨rfl, rfl, rfl⟩ := hproj
  obtain ⟨T₁, addr₁, vr, vs₀, hlr, hdr, her, hes₀, hlen₀, hleaf₀⟩ :=
    ih s₀ r₀ fl₀ cnt₀ hp₁ hdsrc'
  rw [hes] at hes₀
  have hfs : fs = vs₀ := by simpa using hes₀
  subst hfs
  obtain ⟨tys, hft⟩ : ∃ tys, d.ty.fieldTys structs = some tys := by
    unfold fieldOffset at hq1
    rcases hx : d.ty.fieldTys structs with _ | tys
    · rw [hx] at hq1; simp at hq1
    · exact ⟨tys, rfl⟩
  obtain ⟨fs', hes', hfitS⟩ := virt_agg (hinv.virt s₀ d hp₂ hdsrc')
  rw [hes] at hes'
  have hfs' : fs = fs' := by simpa using hes'
  subst hfs'
  have hfitS' : (H.Val.agg fs).fitsIn structs d.ty = true := hc ▸ hfitS
  have hfe : H.Val.fitsEach structs fs tys = true := by
    rw [H.Val.fitsIn_agg_of_ne_enum (Ty.ne_enum_of_fieldTys hft)] at hfitS'
    simpa only [hft] using hfitS'
  have hoff : off = (H.Val.leavesAll (fs.take j)).length := fieldOffset_eq hft hfe hq1
  obtain ⟨-, -, hleaves, -⟩ := aggLayout_spec hq2
  have hfit' : (H.Val.agg vs).fitsIn structs τ = true := hc ▸ hfit
  have hlenx : (H.Val.agg vs).leaves.length = ls.length := fitsIn_leaves_length hfit' hleaves
  refine ⟨T₁, addr₁, vr, hlr, hdr, her, hlenx, fun i hi => ?_⟩
  have hi' : i < (H.Val.agg vs).leaves.length := by omega
  have h1 := H.Val.leavesAll_getElem? hfsj hi'
  rw [← hoff] at h1
  have h2 : (H.Val.leavesAll fs)[off + i]? = some ((H.Val.agg vs).leaves[i]'hi') := by
    rw [h1]; exact List.getElem?_eq_getElem hi'
  have hoi : off + i < cnt₀ := by
    rw [← hlen₀, H.Val.leaves_agg]
    exact (List.getElem?_eq_some_iff.mp h2).1
  have h3 := hleaf₀ (off + i) hoi
  rw [H.Val.leaves_agg] at h3
  rw [← h1, h3, Nat.add_assoc]

/-- A view in scope: the load it reads, in scope, with its value, and the view's value is the slice of
    the load's leaves it names. -/
theorem view_facts (G : Spec structs f f' m geps lds) (hc : c.structs = structs)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk) {w : InjW} {e' e : HEnv}
    {st' st : H.State} (hinv : Inv c f m w b k e' e st' st) :
    ∀ (fuel x r fl cnt : Nat), projView structs (aggDefs f) fuel x = some (r, fl, cnt) →
      DomAt f.skel f.dom b k x →
      ∃ T addr vr vs, (aggDefs f).lookup r = some (.load T addr) ∧ DomAt f.skel f.dom b k r ∧
        e[r]? = some vr ∧ e[x]? = some (.agg vs) ∧ (H.Val.agg vs).leaves.length = cnt ∧
        ∀ i, i < cnt → (H.Val.agg vs).leaves[i]? = vr.leaves[fl + i]?
  | 0, x, r, fl, cnt, h, hdom => by simp [projView] at h
  | fuel + 1, x, r, fl, cnt, h, hdom => by
    have hproj := h
    simp only [projView] at h
    obtain ⟨x₁, hx₁⟩ : ∃ y, (aggDefs f).lookup x = y := ⟨_, rfl⟩
    rw [hx₁] at h
    rcases x₁ with _ | ⟨T₀, a₀⟩ | ⟨τ, s₀, j⟩ | ⟨T, addr⟩ | T₀
    · simp at h
    · simp at h
    rotate_left 2
    · simp at h
    · obtain ⟨r₀, fl₀, cnt₀, d, hp₁, hp₂⟩ := projView_ext_inv hproj hx₁
      obtain ⟨vs, ba, ka, fs, hea, hfit, hSa, hdsrc, hes, hfsj⟩ := hinv.virt x _ hx₁ hdom
      obtain ⟨by', ky, hSy⟩ := aggDefs_stmtAt G.hP hp₂ (projView_not_phi hp₁ hp₂)
      have hdsrc' : DomAt f.skel f.dom b k s₀ := domAt_trans G.hP hinv.reach hb hSa hSy hdsrc hdom
      obtain ⟨T₁, addr₁, vr, hlr, hdr, her, hlenx, hleafx⟩ := view_ext_facts G hc hinv
        (fuel := fuel) (fun s₀' r₀' fl₀' cnt₀' hp hd =>
          view_facts G hc hb hinv fuel s₀' r₀' fl₀' cnt₀' hp hd) hx₁ hproj hfit hes hfsj hdsrc'
      exact ⟨T₁, addr₁, vr, vs, hlr, hdr, her, hea, hlenx, hleafx⟩
    · simp only at h
      obtain ⟨y, hy⟩ : ∃ y, aggLayout structs T = y := ⟨_, rfl⟩
      rw [hy] at h
      rcases y with _ | ls
      · simp at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨vs, ba, ka, hea, hfit, hSa⟩ := hinv.virt x _ hx₁ hdom
      obtain ⟨-, -, hleaves, -⟩ := aggLayout_spec hy
      have hfit' : (H.Val.agg vs).fitsIn structs T = true := hc ▸ hfit
      exact ⟨T, addr, .agg vs, vs, hx₁, hdom, hea, hea, fitsIn_leaves_length hfit' hleaves,
        fun i _ => by simp⟩

/-- The sources of a view are the loads of the leaves of the aggregate it is read from, and are the
    leaves of the view. -/
theorem snap_sound (G : Spec structs f f' m geps lds) (hc : c.structs = structs)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk) {w : InjW} {e' e : HEnv}
    {st' st : H.State} (hinv : Inv c f m w b k e' e st' st) {x r fl cnt : Nat}
    {srcs : List LeafSrc} (hproj : projView structs (aggDefs f) sizeFuel x = some (r, fl, cnt))
    (hdom : DomAt f.skel f.dom b k x) (hsn : snapSrcs (m.snaps.lookup r) fl cnt = .ok srcs)
    {vs : List H.Val} (hea : e[x]? = some (.agg vs)) :
    (∀ s ∈ srcs, SrcPre (m.rn) e' st' s) ∧
      ∀ us, List.Forall₂ (SrcAt (m.rn) e' st') srcs us → ValsRel w.inj us (H.Val.agg vs).leaves := by
  obtain ⟨T, addr, vr, vs₀, hlr, hdr, her, hea₀, hlen, hleaf⟩ :=
    view_facts G hc hb hinv sizeFuel x r fl cnt hproj hdom
  rw [hea] at hea₀
  have hvs : vs = vs₀ := by simpa using hea₀
  subst hvs
  obtain ⟨ps, hps, hslen, hi⟩ := snapSrcs_inv hsn
  obtain ⟨vr', her', hsnap⟩ := hinv.snap r T addr ps hlr hps hdr
  rw [her] at her'
  have hvr : vr = vr' := by simpa using her'
  subst hvr
  refine ⟨fun s hs => ?_, fun us hus => ?_⟩
  · obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨l, rfl, -⟩ := hi i s hi'
    trivial
  · refine valsRel_of_get (by rw [← hus.length_eq, hslen]; exact hlen.symm) fun i u v hu hv => ?_
    have hiu : i < us.length := (List.getElem?_eq_some_iff.mp hu).1
    have hic : i < cnt := by rw [← hslen, hus.length_eq]; exact hiu
    obtain ⟨s, hs⟩ : ∃ s, srcs[i]? = some s :=
      ⟨srcs[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨l, rfl, hlk⟩ := hi i s hs
    have hsa := forall₂_getElem? hus hs hu
    cases hsa with
    | snap hel =>
      obtain ⟨v', vl, hv', hvl, hr⟩ := hsnap (fl + i) l (S11a.lookup_mem hlk)
      rw [hel] at hv'
      have hu' : u = v' := by simpa using hv'
      have := hleaf i hic
      rw [hv, hvl] at this
      have hvv : v = vl := by simpa using this
      rw [hu', hvv]
      exact hr

theorem zeroLeaf_rel (ρ : Inj) (ty : Ty) : ValRel ρ (zeroLeaf ty) (zeroLeaf ty) := by
  cases ty <;> exact ValRel.int

theorem valsRel_zeros {ρ : Inj} : ∀ ls : List Leaf,
    ValsRel ρ (ls.map fun l => zeroLeaf l.ty) (ls.map fun l => zeroLeaf l.ty)
  | [] => .nil
  | l :: ls => .cons (zeroLeaf_rel ρ l.ty) (valsRel_zeros ls)

/-- What a window reads for the later leaves of a `zero.T` is their zeros. -/
theorem forall₂_zeroTails_eq {ren : Nat → Nat} {e : HEnv} {st : H.State} :
    ∀ (ls : List Leaf) {us : List H.Val},
      List.Forall₂ (SrcAt ren e st) (ls.map fun l => LeafSrc.zeroTail l.ty) us →
      us = ls.map fun l => zeroLeaf l.ty
  | [], us, h => by simpa using h
  | l :: ls, us, h => by
    simp only [List.map_cons] at h
    cases h with
    | cons hr hrest =>
      cases hr
      rw [forall₂_zeroTails_eq ls hrest]
      rfl

/-- The sources of the fields of an `agg.make`, given what holds of the sources of an aggregate
    operand (`ih`). -/
theorem fields_sound (Gs : Spec structs f f' m geps lds) (hc : c.structs = structs)
    {b k : Nat} {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hinv : Inv c f m w b k e' e st' st) {fuel : Nat}
    (ih : ∀ (y : Nat) (F' : Ty) (srcs' : List LeafSrc),
      aggSrcs structs f.decls (aggDefs f) m snap fuel y F' = .ok srcs' → DomAt f.skel f.dom b k y →
      ∃ v, e[y]? = some v ∧ v.fitsIn c.structs F' = true ∧
        (∀ s ∈ srcs', SrcPre (m.rn) e' st' s) ∧
        ∀ us, List.Forall₂ (SrcAt (m.rn) e' st') srcs' us →
          ValsRel w.inj us v.leaves) :
    ∀ (args : List AggArg) (fs : List Ty) (vs : List H.Val) (ss : List (List LeafSrc)),
      args.mapM (H.evalAggArg c e) = some vs → H.Val.fitsEach c.structs vs fs = true →
      (args.zip fs).mapM (fun p : AggArg × Ty => fieldSrcs structs f.decls
        (fun y G => aggSrcs structs f.decls (aggDefs f) m snap fuel y G) p.1 p.2) = .ok ss →
      (∀ o ∈ args.filterMap AggArg.operand?, ∀ y ∈ o.ids, y ∈ f.ids) →
      (∀ o ∈ args.filterMap AggArg.operand?, ∀ y ∈ o.ids, y ∈ m.views.map (·.1) →
        DomAt f.skel f.dom b k y) →
      (∀ y dd, AggArg.op (.var y) ∈ args → (aggDefs f).lookup y = some dd →
        DomAt f.skel f.dom b k y) →
      (∀ s ∈ ss.flatten, SrcPre (m.rn) e' st' s) ∧
        ∀ us, List.Forall₂ (SrcAt (m.rn) e' st') ss.flatten us →
          ValsRel w.inj us (H.Val.leavesAll vs)
  | [], fs, vs, ss, hos, hfe, hm, hK, hdomO, hdom => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at hos
    subst hos
    simp only [List.zip_nil_left, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm
    subst hm
    refine ⟨by simp, fun us hus => ?_⟩
    simp only [List.flatten_nil] at hus
    cases hus
    exact ValsRel.nil
  | a :: args, fs, vs, ss, hos, hfe, hm, hK, hdomO, hdom => by
    obtain ⟨v₀, vs₁, hv₀, hvs₁, rfl⟩ := (mapM_cons_some _ _ _ _).mp hos
    cases fs with
    | nil => simp [H.Val.fitsEach] at hfe
    | cons G fs₁ =>
    simp only [H.Val.fitsEach, Bool.and_eq_true] at hfe
    rw [List.zip_cons_cons] at hm
    obtain ⟨s₀, ss₁, hs₀, hrest, rfl⟩ := (mapM_ok_cons _ _ _ _).mp hm
    obtain ⟨hpre₁, hrel₁⟩ := fields_sound Gs hc hinv ih args fs₁ vs₁ ss₁ hvs₁ hfe.2 hrest
      (fun o ho y hy => hK o (by
        obtain ⟨x, hx, hxo⟩ := List.mem_filterMap.mp ho
        exact List.mem_filterMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxo⟩) y hy)
      (fun o ho y hy => hdomO o (by
        obtain ⟨x, hx, hxo⟩ := List.mem_filterMap.mp ho
        exact List.mem_filterMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxo⟩) y hy)
      (fun y dd hy hlk => hdom y dd (List.mem_cons_of_mem _ hy) hlk)
    simp only [List.flatten_cons, H.Val.leavesAll]
    have hsplit : ∀ {us : List H.Val}, List.Forall₂ (SrcAt (m.rn) e' st')
        (s₀ ++ ss₁.flatten) us → ∃ us₁ us₂, us = us₁ ++ us₂ ∧
          List.Forall₂ (SrcAt (m.rn) e' st') s₀ us₁ ∧ 
          ValsRel w.inj us₂ (H.Val.leavesAll vs₁) := by
      intro us hus
      obtain ⟨us₁, us₂, rfl, h1, h2⟩ := forall₂_append_split hus
      exact ⟨us₁, us₂, rfl, h1, hrel₁ us₂ h2⟩
    rcases fieldSrcs_inv hs₀ with ⟨zT, rfl, rfl, hvz, hht, hzc⟩ | ⟨o, rfl, hvG, hao, rfl⟩ |
        ⟨y, rfl, hvG, hdl, hrec⟩
    · -- a `zero.T` field
      have hz : H.Val.zeroOf structs sizeFuel zT = some v₀ := by
        have := (H.evalAggArg_zero_some hv₀).2.2
        simpa [hc] using this
      rcases hzc with ⟨hlz, rfl⟩ | ⟨l, ls, hlz, rfl⟩
      · -- no leaf
        have hl0 : v₀.leaves = [] := zeroOf_leaves hz hlz
        refine ⟨fun s hs => hpre₁ s (by simpa using hs), fun us hus => ?_⟩
        obtain ⟨us₁, us₂, rfl, h1, h2⟩ := hsplit hus
        cases h1
        rw [hl0]
        simpa using h2
      · -- runtime leaves: the zeros of the leaves
        have hl0 := zeroOf_leaves_eq structs sizeFuel zT v₀ (l :: ls) hz hlz
        refine ⟨fun s hs => ?_, fun us hus => ?_⟩
        · rcases List.mem_append.mp hs with hs | hs
          · rcases List.mem_cons.mp hs with rfl | hs
            · trivial
            · obtain ⟨l', -, rfl⟩ := List.mem_map.mp hs
              trivial
          · exact hpre₁ s hs
        · obtain ⟨us₁, us₂, rfl, h1, h2⟩ := hsplit (by simpa using hus)
          cases h1 with
          | cons hr hrest =>
            cases hr
            rw [forall₂_zeroTails_eq ls hrest, hl0]
            simp only [List.map_cons]
            exact ValsRel.append (.cons (zeroLeaf_rel _ _) (valsRel_zeros ls)) h2
    · -- a scalar operand is its own leaf
      have hev : H.evalOp e o = some v₀ := hv₀
      have hfit₀ : v₀.fits G = true := by
        rw [← H.Val.fitsIn_eq_fits_of_value hvG v₀]; exact hfe.1
      have hl1 : v₀.leaves = [v₀] := H.Val.leaves_scalar (H.Val.isScalar_of_fits hfit₀)
      have hko : ∀ y ∈ o.ids, y ∈ f.ids := hK o (List.mem_filterMap.mpr
        ⟨.op o, List.mem_cons_self .., rfl⟩)
      refine ⟨fun s hs => ?_, fun us hus => ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · simp only [List.mem_singleton] at hs
          subst hs
          trivial
        · exact hpre₁ s hs
      · obtain ⟨us₁, us₂, rfl, h1, h2⟩ := hsplit hus
        cases h1 with
        | cons hr hnil =>
          cases hnil
          cases hr with
          | op hu =>
            rw [hl1]
            exact ValsRel.cons (window_val (keys := o.ids) (fun y hy => hy)
              (hinv.envOps Gs (fun y hy => ⟨hko y hy, hdomO o (List.mem_filterMap.mpr
                ⟨.op o, List.mem_cons_self .., rfl⟩) y hy⟩)) hu hev) h2
    · -- an aggregate operand: its sources
      have hev : e[y]? = some v₀ := hv₀
      obtain ⟨dd, hlk⟩ := aggSrcs_lookup hrec
      obtain ⟨vy, hey, -, hpre₀, hrel₀⟩ := ih y G s₀ hrec
        (hdom y dd (List.mem_cons_self ..) hlk)
      rw [hev] at hey
      cases hey
      refine ⟨fun s hs => ?_, fun us hus => ?_⟩
      · rcases List.mem_append.mp hs with hs | hs
        · exact hpre₀ s hs
        · exact hpre₁ s hs
      · obtain ⟨us₁, us₂, rfl, h1, h2⟩ := hsplit hus
        exact ValsRel.append (hrel₀ us₁ h1) h2

/-- The sources of an aggregate that has a slot are the leaves of its slot, which hold its
    leaves. -/
theorem slotSrcs_sound (hc : c.structs = structs) {b k : Nat} {w : InjW} {e' e : HEnv}
    {st' st : H.State} (hinv : Inv c f m w b k e' e st' st) {x : Nat} {d : AggDef} {sl : Nat}
    {T : Ty} {ls : List Leaf} {vs : List H.Val} (hD : (aggDefs f).lookup x = some d)
    (hdom : DomAt f.skel f.dom b k x) (hso : m.slotOf.lookup x = some sl)
    (hsl : m.slots.lookup sl = some T) (hlay : aggLayout structs T = some ls)
    (hea : e[x]? = some (.agg vs)) (hfit : (H.Val.agg vs).fitsIn c.structs T = true) :
    (∀ s ∈ (ls.zipIdx).map (fun (l, k) => LeafSrc.slot sl T k l), SrcPre (m.rn) e' st' s) ∧
      ∀ us, List.Forall₂ (SrcAt (m.rn) e' st')
        ((ls.zipIdx).map fun (l, k) => LeafSrc.slot sl T k l) us →
        ValsRel w.inj us (H.Val.agg vs).leaves := by
  obtain ⟨b'', us', v, hep, hev, hrel, hcells⟩ := hinv.cont x d sl hD hso hdom
  rw [hea] at hev
  have hv : v = .agg vs := (Option.some.inj hev).symm
  subst hv
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [List.mem_map] at hs
    obtain ⟨⟨l, i⟩, hli, rfl⟩ := hs
    have hl : ls[i]? = some l := List.mk_mem_zipIdx_iff_getElem?.mp hli
    obtain ⟨u, -, hsa⟩ := slotSrc_at hc hinv.slots hsl hlay hfit hep hrel hcells hl
    exact ⟨u, hsa⟩
  · intro us hus
    rw [slotSrcs_eq hc hinv.slots hsl hlay hfit hep hrel hcells hus]
    exact hrel

/-- What the sources of an aggregate in scope are: every one can be read, and the values a window
    reads from them, whatever the output's operands evaluate to, are related to the leaves of the
    aggregate the input has. -/
theorem aggSrcs_sound (G : Spec structs f f' m geps lds) (hc : c.structs = structs)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk) {w : InjW} {e' e : HEnv}
    {st' st : H.State} (hinv : Inv c f m w b k e' e st' st) :
    ∀ (fuel x : Nat) (F : Ty) (srcs : List LeafSrc),
      aggSrcs structs f.decls (aggDefs f) m snap fuel x F = .ok srcs → DomAt f.skel f.dom b k x →
      ∃ v, e[x]? = some v ∧ v.fitsIn c.structs F = true ∧
        (∀ s ∈ srcs, SrcPre (m.rn) e' st' s) ∧
        ∀ us, List.Forall₂ (SrcAt (m.rn) e' st') srcs us → ValsRel w.inj us v.leaves
  | 0, x, F, srcs, h, hdom => by simp [aggSrcs] at h
  | fuel + 1, x, F, srcs, h, hdom => by
    obtain ⟨dd, hD⟩ := aggSrcs_lookup h
    cases dd with
    | ext T s' j' =>
      obtain ⟨hTF, hcase⟩ := aggSrcs_view_inv h (.inl ⟨s', j', hD⟩)
      subst hTF
      obtain ⟨vs, ba, ka, fs, hea, hfit, hSa, -, -, -⟩ := hinv.virt x _ hD hdom
      rcases hcase with ⟨sl, ls, hso, hsl, hlay, rfl⟩ | ⟨r, fl, cnt, hproj, hsn⟩
      · obtain ⟨hpre, hrel⟩ := slotSrcs_sound hc hinv hD hdom hso hsl hlay hea hfit
        exact ⟨.agg vs, hea, hfit, hpre, hrel⟩
      · obtain ⟨hpre, hrel⟩ := snap_sound G hc hb hinv hproj hdom hsn hea
        exact ⟨.agg vs, hea, hfit, hpre, hrel⟩
    | load T a =>
      obtain ⟨hTF, hcase⟩ := aggSrcs_view_inv h (.inr ⟨a, hD⟩)
      subst hTF
      obtain ⟨vs, ba, ka, hea, hfit, hSa⟩ := hinv.virt x _ hD hdom
      rcases hcase with ⟨sl, ls, hso, hsl, hlay, rfl⟩ | ⟨r, fl, cnt, hproj, hsn⟩
      · obtain ⟨hpre, hrel⟩ := slotSrcs_sound hc hinv hD hdom hso hsl hlay hea hfit
        exact ⟨.agg vs, hea, hfit, hpre, hrel⟩
      · obtain ⟨hpre, hrel⟩ := snap_sound G hc hb hinv hproj hdom hsn hea
        exact ⟨.agg vs, hea, hfit, hpre, hrel⟩
    | phi T =>
      obtain ⟨hTF, sl, ls, hso, hsl, hlay, rfl⟩ := aggSrcs_phi_inv h hD
      subst hTF
      obtain ⟨vs, ba, hea, hfit, hP⟩ := hinv.virt x _ hD hdom
      obtain ⟨hpre, hrel⟩ := slotSrcs_sound hc hinv hD hdom hso hsl hlay hea hfit
      exact ⟨.agg vs, hea, hfit, hpre, hrel⟩
    | make T args =>
      obtain ⟨hTF, hh, fs, ss, hft, hlen, hm, rfl⟩ := aggSrcs_make_inv h hD
      subst hTF
      obtain ⟨vs, ba, ka, hea, hos, hfit, hSa, hopsd⟩ := hinv.virt x _ hD hdom
      have hfe : H.Val.fitsEach c.structs vs fs = true := by
        have hf2 := hfit
        simp only [hc] at hf2 ⊢
        rw [H.Val.fitsIn_agg_of_ne_enum (Ty.ne_enum_of_fieldTys hft)] at hf2
        simpa only [hft] using hf2
      obtain ⟨hpre, hrel⟩ := fields_sound G hc hinv
        (fun y F' srcs' h' hd' => aggSrcs_sound G hc hb hinv fuel y F' srcs' h' hd')
        args fs vs ss hos hfe hm (aggDefs_keys hD)
        (fun o ho y hy hyv => by
          obtain ⟨by', ky, hSy⟩ := G.views_stmtAt hyv
          exact domAt_trans G.hP hinv.reach hb hSa hSy
            (hopsd o ho y (Operand.eq_var_of_mem_ids hy)) hdom)
        (fun y dd hy hlk =>
          domAt_trans_agg G.hP hinv.reach hb hSa hlk
            (hopsd (.var y) (List.mem_filterMap.mpr ⟨.op (.var y), hy, rfl⟩) y rfl) hdom)
      exact ⟨.agg vs, hea, hfit, hpre, fun us hus => by
        rw [H.Val.leaves_agg]; exact hrel us hus⟩

end sound

end Fe.Sonatina.Stage3.Place.MemLeg
