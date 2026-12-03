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

/-! ## Inverting `aggSrcs` -/

section inv

variable {structs : List (String × List Ty)} {decls : List (Nat × Ty)} {D : List (Nat × AggDef)}
  {m : LegMap}

theorem fieldSrcs_inv {rec : Nat → Ty → Except String (List LeafSrc)} {arg : AggArg} {G : Ty}
    {ss : List LeafSrc} (h : fieldSrcs structs decls rec arg G = .ok ss) :
    (∃ zT, arg = .zero zT ∧ zT = G ∧ Ty.value zT = false ∧ Ty.hType structs sizeFuel zT = true ∧
      aggLeaves structs sizeFuel zT = some [] ∧ ss = []) ∨
    (∃ o, arg = .op o ∧ Ty.value G = true ∧ argOk structs decls G o = true ∧ ss = [.op o]) ∨
    (∃ y, arg = .op (.var y) ∧ Ty.value G = false ∧ decls.lookup y = some G ∧ rec y G = .ok ss) := by
  cases arg with
  | zero zT =>
    left
    simp only [fieldSrcs] at h
    by_cases hc : (decide (zT = G) && !Ty.value zT && Ty.hType structs sizeFuel zT &&
        aggLeaves structs sizeFuel zT == some []) = true
    · rw [ite_eq_left hc] at h
      simp only [Except.ok.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      exact ⟨zT, rfl, h1, h2, h3, h4, h.symm⟩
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
    (h : aggSrcs structs decls D m fuel x F = .ok srcs) : ∃ dd, D.lookup x = some dd := by
  cases fuel with
  | zero => simp [aggSrcs] at h
  | succ fuel =>
    simp only [aggSrcs] at h
    rcases hD : D.lookup x with _ | dd
    · rw [hD] at h; simp at h
    · exact ⟨dd, rfl⟩

theorem aggSrcs_make_inv {fuel x : Nat} {F : Ty} {srcs : List LeafSrc} {T : Ty}
    {args : List AggArg} (h : aggSrcs structs decls D m (fuel + 1) x F = .ok srcs)
    (hD : D.lookup x = some (.make T args)) :
    T = F ∧ Ty.hType structs sizeFuel T = true ∧ ∃ fs ss, T.fieldTys structs = some fs ∧
      args.length = fs.length ∧
      (args.zip fs).mapM (fun p : AggArg × Ty =>
        fieldSrcs structs decls (fun y G => aggSrcs structs decls D m fuel y G) p.1 p.2) =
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
      fieldSrcs structs decls (fun y G => aggSrcs structs decls D m fuel y G) p.1 p.2) = y :=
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

theorem aggSrcs_ext_inv {fuel x : Nat} {F : Ty} {srcs : List LeafSrc} {T : Ty} {s' j' : Nat}
    (h : aggSrcs structs decls D m (fuel + 1) x F = .ok srcs)
    (hD : D.lookup x = some (.ext T s' j')) :
    T = F ∧
      ((∃ r fl cnt, projView structs D sizeFuel x = some (r, fl, cnt) ∧
          snapSrcs (m.snaps.lookup r) fl cnt = .ok srcs) ∨
        (projView structs D sizeFuel x = none ∧ ∃ sl ls, m.slotOf.lookup x = some sl ∧
          m.slots.lookup sl = some T ∧ aggLayout structs T = some ls ∧
          srcs = (ls.zipIdx).map fun (l, k) => LeafSrc.slot sl T k l)) := by
  simp only [aggSrcs, hD] at h
  by_cases h1 : T ≠ F
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  refine ⟨by simpa using h1, ?_⟩
  obtain ⟨pv, hpv⟩ : ∃ pv, projView structs D sizeFuel x = pv := ⟨_, rfl⟩
  rw [hpv] at h
  rcases pv with _ | ⟨r, fl, cnt⟩
  · right
    refine ⟨hpv, ?_⟩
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
  · left
    exact ⟨r, fl, cnt, hpv, h⟩

theorem aggSrcs_load_inv {fuel x : Nat} {F : Ty} {srcs : List LeafSrc} {T : Ty} {a : Operand}
    (h : aggSrcs structs decls D m (fuel + 1) x F = .ok srcs)
    (hD : D.lookup x = some (.load T a)) :
    T = F ∧ ∃ r fl cnt, projView structs D sizeFuel x = some (r, fl, cnt) ∧
      snapSrcs (m.snaps.lookup r) fl cnt = .ok srcs := by
  simp only [aggSrcs, hD] at h
  by_cases h1 : T ≠ F
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  refine ⟨by simpa using h1, ?_⟩
  obtain ⟨pv, hpv⟩ : ∃ pv, projView structs D sizeFuel x = pv := ⟨_, rfl⟩
  rw [hpv] at h
  rcases pv with _ | ⟨r, fl, cnt⟩
  · simp at h
  · exact ⟨r, fl, cnt, hpv, h⟩

theorem LegMap.snap_mem {m : LegMap} {r j l : Nat} {ps : List (Nat × Nat)}
    (hps : m.snaps.lookup r = some ps) (hl : ps.lookup j = some l) : l ∈ m.snapIds :=
  List.mem_flatMap.mpr ⟨(r, ps), Steps.mem_of_lookup hps,
    List.mem_map.mpr ⟨(j, l), S11a.lookup_mem hl, rfl⟩⟩

/-- The sources of an aggregate are well-formed, read operands of the function, read the slots of
    `extract_value` aggregates, and read loads of the snapshots. -/
theorem aggSrcs_ok {ids : List Nat}
    (hK : ∀ a T args, D.lookup a = some (.make T args) → ∀ o ∈ args.filterMap AggArg.operand?,
      ∀ y ∈ o.ids, y ∈ ids) :
    ∀ (fuel x : Nat) (F : Ty) (srcs : List LeafSrc),
      aggSrcs structs decls D m fuel x F = .ok srcs →
      ∀ s ∈ srcs, s.Ok structs ∧ (∀ o, s = .op o → ∀ y ∈ o.ids, y ∈ ids) ∧
        (∀ sl sT k leaf, s = .slot sl sT k leaf → ∃ y s' j, D.lookup y = some (.ext sT s' j) ∧
          m.slotOf.lookup y = some sl ∧ m.slots.lookup sl = some sT) ∧
        ∀ l, s = .snap l → l ∈ m.snapIds
  | 0, x, F, srcs, h, s, hs => by simp [aggSrcs] at h
  | fuel + 1, x, F, srcs, h, s, hs => by
    obtain ⟨dd, hD⟩ := aggSrcs_lookup h
    cases dd with
    | make T args =>
      obtain ⟨-, -, fs, ss, -, -, hm, rfl⟩ := aggSrcs_make_inv h hD
      obtain ⟨⟨arg, G⟩, hpm, sa, hsa, hsm⟩ := mapM_flatten_mem _ _ ss s hm hs
      have harg : arg ∈ args := (List.of_mem_zip hpm).1
      rcases fieldSrcs_inv hsa with ⟨zT, -, -, -, -, -, rfl⟩ | ⟨o, rfl, -, -, rfl⟩ |
          ⟨y, -, -, -, hy⟩
      · simp at hsm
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
      obtain ⟨-, hcase⟩ := aggSrcs_ext_inv h hD
      rcases hcase with ⟨r, fl, cnt, -, hsn⟩ | ⟨-, sl, ls, hso, hsl, hl, rfl⟩
      · obtain ⟨ps, hps, -, hi⟩ := snapSrcs_inv hsn
        obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hs
        obtain ⟨l, rfl, hlk⟩ := hi i s hi'
        exact ⟨trivial, (fun o ho => by cases ho), (fun sl' sT k' leaf hh => by cases hh),
          fun l' hl' => by cases hl'; exact LegMap.snap_mem hps hlk⟩
      · simp only [List.mem_map] at hs
        obtain ⟨⟨l, k⟩, hlk, rfl⟩ := hs
        have hlk' : ls[k]? = some l := List.mk_mem_zipIdx_iff_getElem?.mp hlk
        refine ⟨⟨ls, hl, hlk'⟩, ?_, ?_, fun l' hh => by cases hh⟩
        · intro o ho
          cases ho
        · intro sl' sT k' leaf hh
          cases hh
          exact ⟨x, s', j', hD, hso, hsl⟩
    | load T a =>
      obtain ⟨-, r, fl, cnt, -, hsn⟩ := aggSrcs_load_inv h hD
      obtain ⟨ps, hps, -, hi⟩ := snapSrcs_inv hsn
      obtain ⟨i, hi'⟩ := List.mem_iff_getElem?.mp hs
      obtain ⟨l, rfl, hlk⟩ := hi i s hi'
      exact ⟨trivial, (fun o ho => by cases ho), (fun sl' sT k' leaf hh => by cases hh),
        fun l' hl' => by cases hl'; exact LegMap.snap_mem hps hlk⟩

end inv

/-! ## The values of the sources -/

section sound

variable {c : H.Ctx} {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap}
  {geps lds : List Nat}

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
    simp only [projView] at h
    obtain ⟨x₁, hx₁⟩ : ∃ y, (aggDefs f).lookup x = y := ⟨_, rfl⟩
    rw [hx₁] at h
    rcases x₁ with _ | ⟨T₀, a₀⟩ | ⟨τ, s₀, j⟩ | ⟨T, addr⟩
    · simp at h
    · simp at h
    · simp only at h
      obtain ⟨p₁, hp₁⟩ : ∃ p, projView structs (aggDefs f) fuel s₀ = p := ⟨_, rfl⟩
      obtain ⟨p₂, hp₂⟩ : ∃ p, (aggDefs f).lookup s₀ = p := ⟨_, rfl⟩
      rw [hp₁, hp₂] at h
      rcases p₁ with _ | ⟨r₀, fl₀, cnt₀⟩
      · simp at h
      rcases p₂ with _ | d
      · simp at h
      simp only at h
      obtain ⟨q1, hq1⟩ : ∃ q, fieldOffset structs d.ty j = q := ⟨_, rfl⟩
      obtain ⟨q2, hq2⟩ : ∃ q, aggLayout structs τ = q := ⟨_, rfl⟩
      rw [hq1, hq2] at h
      rcases q1 with _ | off
      · simp at h
      rcases q2 with _ | ls
      · simp at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨vs, ba, ka, fs, hea, hfit, hSa, hdsrc, hes, hfsj⟩ := hinv.virt x _ hx₁ hdom
      obtain ⟨by', ky, hSy⟩ := aggDefs_stmtAt G.hP hp₂
      have hdsrc' : DomAt f.skel f.dom b k s₀ := domAt_trans G.hP hinv.reach hb hSa hSy hdsrc hdom
      obtain ⟨T₁, addr₁, vr, vs₀, hlr, hdr, her, hes₀, hlen₀, hleaf₀⟩ :=
        view_facts G hc hb hinv fuel s₀ r₀ fl₀ cnt₀ hp₁ hdsrc'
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
        simpa only [H.Val.fitsIn, hft] using hfitS'
      have hoff : off = (H.Val.leavesAll (fs.take j)).length := fieldOffset_eq hft hfe hq1
      obtain ⟨-, -, hleaves, -⟩ := aggLayout_spec hq2
      have hfit' : (H.Val.agg vs).fitsIn structs τ = true := hc ▸ hfit
      have hlenx : (H.Val.agg vs).leaves.length = ls.length := fitsIn_leaves_length hfit' hleaves
      refine ⟨T₁, addr₁, vr, vs, hlr, hdr, her, hea, hlenx, fun i hi => ?_⟩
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

/-- The sources of the fields of an `agg.make`, given what holds of the sources of an aggregate
    operand (`ih`). -/
theorem fields_sound (Gs : Spec structs f f' m geps lds) (hc : c.structs = structs)
    {b k : Nat} {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hinv : Inv c f m w b k e' e st' st) {fuel : Nat}
    (ih : ∀ (y : Nat) (F' : Ty) (srcs' : List LeafSrc),
      aggSrcs structs f.decls (aggDefs f) m fuel y F' = .ok srcs' → DomAt f.skel f.dom b k y →
      ∃ v, e[y]? = some v ∧ v.fitsIn c.structs F' = true ∧
        (∀ s ∈ srcs', SrcPre (m.rn) e' st' s) ∧
        ∀ us, List.Forall₂ (SrcAt (m.rn) e' st') srcs' us →
          ValsRel w.inj us v.leaves) :
    ∀ (args : List AggArg) (fs : List Ty) (vs : List H.Val) (ss : List (List LeafSrc)),
      args.mapM (H.evalAggArg c e) = some vs → H.Val.fitsEach c.structs vs fs = true →
      (args.zip fs).mapM (fun p : AggArg × Ty => fieldSrcs structs f.decls
        (fun y G => aggSrcs structs f.decls (aggDefs f) m fuel y G) p.1 p.2) = .ok ss →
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
    rcases fieldSrcs_inv hs₀ with ⟨zT, rfl, rfl, hvz, hht, hlz, rfl⟩ | ⟨o, rfl, hvG, hao, rfl⟩ |
        ⟨y, rfl, hvG, hdl, hrec⟩
    · -- a `zero.T` field has no leaf
      have hz : H.Val.zeroOf structs sizeFuel zT = some v₀ := by
        have := hv₀
        simp only [H.evalAggArg, hvz] at this
        simpa [hc] using this
      have hl0 : v₀.leaves = [] := zeroOf_leaves hz hlz
      refine ⟨fun s hs => hpre₁ s (by simpa using hs), fun us hus => ?_⟩
      obtain ⟨us₁, us₂, rfl, h1, h2⟩ := hsplit hus
      cases h1
      rw [hl0]
      simpa using h2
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

/-- What the sources of an aggregate in scope are: every one can be read, and the values a window
    reads from them, whatever the output's operands evaluate to, are related to the leaves of the
    aggregate the input has. -/
theorem aggSrcs_sound (G : Spec structs f f' m geps lds) (hc : c.structs = structs)
    {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk) {w : InjW} {e' e : HEnv}
    {st' st : H.State} (hinv : Inv c f m w b k e' e st' st) :
    ∀ (fuel x : Nat) (F : Ty) (srcs : List LeafSrc),
      aggSrcs structs f.decls (aggDefs f) m fuel x F = .ok srcs → DomAt f.skel f.dom b k x →
      ∃ v, e[x]? = some v ∧ v.fitsIn c.structs F = true ∧
        (∀ s ∈ srcs, SrcPre (m.rn) e' st' s) ∧
        ∀ us, List.Forall₂ (SrcAt (m.rn) e' st') srcs us → ValsRel w.inj us v.leaves
  | 0, x, F, srcs, h, hdom => by simp [aggSrcs] at h
  | fuel + 1, x, F, srcs, h, hdom => by
    obtain ⟨dd, hD⟩ := aggSrcs_lookup h
    cases dd with
    | ext T s' j' =>
      obtain ⟨hTF, hcase⟩ := aggSrcs_ext_inv h hD
      subst hTF
      obtain ⟨vs, ba, ka, fs, hea, hfit, hSa, -, -, -⟩ := hinv.virt x _ hD hdom
      rcases hcase with ⟨r, fl, cnt, hproj, hsn⟩ | ⟨-, sl, ls, hso, hsl, hlay, rfl⟩
      · obtain ⟨hpre, hrel⟩ := snap_sound G hc hb hinv hproj hdom hsn hea
        exact ⟨.agg vs, hea, hfit, hpre, hrel⟩
      · obtain ⟨b'', us', v, hep, hev, hrel, hcells⟩ := hinv.cont x _ sl hD hso hdom
        rw [hea] at hev
        have hv : v = .agg vs := (Option.some.inj hev).symm
        subst hv
        refine ⟨.agg vs, hea, hfit, ?_, ?_⟩
        · intro s hs
          simp only [List.mem_map] at hs
          obtain ⟨⟨l, i⟩, hli, rfl⟩ := hs
          have hl : ls[i]? = some l := List.mk_mem_zipIdx_iff_getElem?.mp hli
          obtain ⟨u, -, hsa⟩ := slotSrc_at hc hinv.slots hsl hlay hfit hep hrel hcells hl
          exact ⟨u, hsa⟩
        · intro us hus
          rw [slotSrcs_eq hc hinv.slots hsl hlay hfit hep hrel hcells hus]
          exact hrel
    | load T a =>
      obtain ⟨hTF, r, fl, cnt, hproj, hsn⟩ := aggSrcs_load_inv h hD
      subst hTF
      obtain ⟨vs, ba, ka, hea, hfit, hSa⟩ := hinv.virt x _ hD hdom
      obtain ⟨hpre, hrel⟩ := snap_sound G hc hb hinv hproj hdom hsn hea
      exact ⟨.agg vs, hea, hfit, hpre, hrel⟩
    | make T args =>
      obtain ⟨hTF, hh, fs, ss, hft, hlen, hm, rfl⟩ := aggSrcs_make_inv h hD
      subst hTF
      obtain ⟨vs, ba, ka, hea, hos, hfit, hSa, hopsd⟩ := hinv.virt x _ hD hdom
      have hfe : H.Val.fitsEach c.structs vs fs = true := by
        simpa only [H.Val.fitsIn, hft, hc] using hfit
      obtain ⟨hpre, hrel⟩ := fields_sound G hc hinv
        (fun y F' srcs' h' hd' => aggSrcs_sound G hc hb hinv fuel y F' srcs' h' hd')
        args fs vs ss hos hfe hm (aggDefs_keys hD)
        (fun o ho y hy hyv => by
          obtain ⟨by', ky, hSy⟩ := G.views_stmtAt hyv
          exact domAt_trans G.hP hinv.reach hb hSa hSy
            (hopsd o ho y (Operand.eq_var_of_mem_ids hy)) hdom)
        (fun y dd hy hlk => by
          obtain ⟨by', ky, hSy⟩ := aggDefs_stmtAt G.hP hlk
          exact domAt_trans G.hP hinv.reach hb hSa hSy
            (hopsd (.var y) (List.mem_filterMap.mpr ⟨.op (.var y), hy, rfl⟩) y rfl) hdom)
      exact ⟨.agg vs, hea, hfit, hpre, fun us hus => by
        rw [H.Val.leaves_agg]; exact hrel us hus⟩

end sound

end Fe.Sonatina.Stage3.Place.MemLeg
