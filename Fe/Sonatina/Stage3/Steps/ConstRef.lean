import Fe.Sonatina.Stage3.Steps.ConstRefSites

/-!
# `constref_specialize` (`s3/constref`)

The pass clones a private function `f` for the callers that pass one static `const.ref $g` as its parameter `k` (a function of
the section is `f`, the clone is named `<f>__constref_a<k>_g<G>`), and the callers call the clone.  The object after the pass is
`h'`: it has the clones and the callers' rewritten texts.  The object before it is `h'` with the callers as they were (`P`) and
without the clones (`O`).  The step is **two refinements through `P`** (`s3/constref/PLAN.md` §2), and none of them changes the
conventions of `Cfg/Conv.lean`, whose table `K` answers a call of `g` by a call of the same name:

* `sec_remove`: `O` is refined by `P`.  No function of `O` calls a clone and the entry is no clone, so the clones are never
  run: the convention of a clone is dead, every other function is its own.
* `sec_rewrite`: `P` is refined by `h'`.  A caller is its rewritten self (`ConstRefSites.execFunc_rw`) when the table answers a
  call of a clone as the original's (`clhyp_exec`: `ConstRefClone.clone_exec`, at the depth that run has).

`siteOf P cl` reads the clone `cl` in `P`: the specialisation of its original at the parameter, by an equality of functions.
-/

namespace Fe.Sonatina.Stage3.Place.ConstRef

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The sites -/

/-- What the clone checker needs of a function `f`, a parameter id `p` and the new id `v`, as a boolean. -/
def cloneOkB (f : HFunc) (p v : Nat) : Bool :=
  decide (v ∉ f.ids) && decide ((f.params.map (·.1)).Nodup) &&
    decide (∀ b ∈ f.blocks, (∀ φ ∈ b.phis, φ.dst ≠ p) ∧ ∀ s ∈ b.body, ∀ d ∈ s.dsts, d.1 ≠ p)

theorem cloneOk_of {f : HFunc} {p v : Nat} (h : cloneOkB f p v = true) : CloneOk f p v := by
  simp only [cloneOkB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The clone `cl` of the section `P` read as a site: the clone is the specialisation of its original at the parameter, to the
    `const.ref` it starts with. -/
def siteOf (P : HSection) (cl : Clone.Fn) : Option Site :=
  match P.module.func? cl.orig, P.module.func? cl.name with
  | some f, some f' =>
    match f.params[cl.arg]?, f'.blocks.head?, f.blocks.head? with
    | some p, some b, some _ =>
      match b.body.head? with
      | some ⟨[(v, dty)], .constRef ty g⟩ =>
        if cloneOkB f p.1 v && decide (f' = specialize f cl.name p.1 ⟨[(v, dty)], .constRef ty g⟩ v) then
          some ⟨cl, ty, g⟩
        else none
      | _ => none
    | _, _, _ => none
  | _, _ => none

/-- What a site is: the clone is the specialisation of the original at a parameter, both found in the module. -/
def SiteSpec (P : String → Option HFunc) (q : Site) : Prop :=
  ∃ f f' p pty v dty e0, P q.fn.orig = some f ∧ P q.fn.name = some f' ∧ f.params[q.fn.arg]? = some (p, pty) ∧
    f.blocks.head? = some e0 ∧ CloneOk f p v ∧
    f' = specialize f q.fn.name p ⟨[(v, dty)], .constRef q.ty q.g⟩ v

theorem siteSpec_of {P : HSection} {cl : Clone.Fn} {q : Site} (h : siteOf P cl = some q) :
    SiteSpec P.module.func? q := by
  unfold siteOf at h
  split at h
  · next f f' hf hf' =>
    split at h
    · next p b e hp hb he =>
      split at h
      · next v dty ty g hs =>
        split at h
        · next hc =>
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          refine ⟨f, f', p.1, p.2, v, dty, e, hf, hf', hp, he, cloneOk_of hc.1, hc.2⟩
        · cases h
      · cases h
    · cases h
  · cases h

theorem mapM_mem {α β : Type} {g : α → Option β} : ∀ {l : List α} {cs : List β}, l.mapM g = some cs →
    ∀ q ∈ cs, ∃ a ∈ l, g a = some q
  | [], cs, h, q, hq => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    cases hq
  | a :: l, cs, h, q, hq => by
    obtain ⟨w, ws, hw, hws, rfl⟩ := (MemLeg.mapM_cons_some g a l cs).mp h
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨a, List.mem_cons_self .., hw⟩
    · obtain ⟨a', ha', hg'⟩ := mapM_mem hws q hq'
      exact ⟨a', List.mem_cons_of_mem _ ha', hg'⟩

/-! ## The table answers a call of a clone as the original's -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

theorem depth_exec (P : String → Option HFunc) : ∀ (n : Nat) (g : String) (vs : List H.Val) (st : H.State)
    (o : (HLang c I).FO), Depth (HLang c I) P n g vs st o → ExecFunc (HLang c I) P g vs st o
  | 0, _, _, _, _, h => h.elim
  | n + 1, g, vs, st, o, ⟨f, hf, e, env, he, hp, hr⟩ =>
    ExecFuncO.inline hf ⟨e, env, he, hp, hr.weaken fun g' vs' st' o' h' => depth_exec P n g' vs' st' o' h'⟩

theorem clhyp_exec {P : String → Option HFunc} {cs : List Site} (h : ∀ q ∈ cs, SiteSpec P q) :
    CLhyp (ExecFunc (HLang c I) P) cs := by
  intro q hq vs st o hv hC
  obtain ⟨f, f', p, pty, v, dty, e0, hf, hf', hk, he0, hok, hspec⟩ := h q hq
  obtain ⟨n, hd⟩ := hC.depth
  cases n with
  | zero => exact hd.elim
  | succ m =>
    obtain ⟨fn, hfn, hex⟩ := hd
    rw [hf'] at hfn
    obtain rfl := Option.some.inj hfn
    rw [hspec] at hex
    have hex' := clone_exec hok hk he0 hv hex
    obtain ⟨e, env, he, hp, hr⟩ := hex'
    exact ExecFuncO.inline hf ⟨e, env, he, hp, hr.weaken fun g' vs' st' o' h' => depth_exec P m g' vs' st' o' h'⟩


/-! ## The clones are never run -/

/-- The function calls one of the clones. -/
def callsAny (cl : List Clone.Fn) (g : HFunc) : Bool :=
  g.blocks.any fun b => b.body.any fun s => match s.inst with
    | .base (.call n _) => cl.any (·.name == n)
    | _ => false

theorem find?_filter_eq {α : Type} (p q : α → Bool) : ∀ (l : List α), (∀ x ∈ l, q x = true → p x = true) →
    (l.filter p).find? q = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    have ih := find?_filter_eq p q l fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hp : p x = true
    · rw [List.filter_cons_of_pos hp, List.find?_cons, List.find?_cons, ih]
    · have hq : q x = false := by
        by_contra hq
        exact hp (h x (List.mem_cons_self ..) (by simpa using hq))
      rw [List.filter_cons_of_neg hp, List.find?_cons, hq, ih]

theorem func?_removeFuncs {P : HSection} {cl : List Clone.Fn} {g : String} (h : cl.any (·.name == g) = false) :
    (Clone.removeFuncs P cl).module.func? g = P.module.func? g := by
  unfold HModule.func? Clone.removeFuncs
  refine find?_filter_eq _ _ _ fun x _ hx => ?_
  have : x.name = g := by simpa using hx
  subst this
  simp [h]

/-- **The clones are unreachable**: the section without them is refined by the section with them, when no other function calls a
    clone and the entry is no clone. -/
theorem sec_remove (P : HSection) (cl : List Clone.Fn)
    (hscan : ∀ g ∈ P.module.funcs, cl.any (·.name == g.name) = false → callsAny cl g = false)
    (hentry : cl.any (·.name == P.entry) = false) : H.SecRefines (Clone.removeFuncs P cl) P := by
  let K : ∀ I, String → Conv (Rel2.eqH P.ctx P.ctx I) := fun I g =>
    if cl.any (·.name == g) = true then ⟨fun _ _ => False, fun _ _ _ _ => True⟩ else Conv.id _
  refine secRefinesH_of_conv (S := Clone.removeFuncs P cl) (S' := P) (c' := P.ctx) (c := P.ctx) rfl rfl
    (R := fun I => Rel2.eqH P.ctx P.ctx I) (K := K) (fun _ _ => ()) ?_ ?_ rfl ?_
  · intro I w
    show (K I P.entry).pre () ⟨[], H.State.init w, [], H.State.init w⟩
    simp only [K, hentry, Bool.false_eq_true, ↓reduceIte, Conv.id]
    exact ⟨.nil, rfl⟩
  · intro I out out₀ hh
    have : out = out₀ := hh
    subst this
    exact H.OutRefines.refl _
  · intro g f' hg
    by_cases hcl : cl.any (·.name == g) = true
    · left
      intro I ρ cl' hpre
      simp only [K, hcl, ↓reduceIte] at hpre
    · right
      have hcl' : cl.any (·.name == g) = false := by simpa using hcl
      have hname : f'.name = g := by simpa using List.find?_some hg
      refine ⟨f', by rw [func?_removeFuncs hcl']; exact hg, fun I => ?_⟩
      have hmem : f' ∈ P.module.funcs := List.mem_of_find?_eq_some hg
      have hnc := hscan f' hmem (by rw [hname]; exact hcl')
      subst hname
      have hK : ∀ g', cl.any (·.name == g') = false → K I g' = Conv.id _ := fun g' h' => by
        simp only [K, h', Bool.false_eq_true, ↓reduceIte]
      refine funcSimConv_refl (G := fun n => cl.any (·.name == n) = false) (fundEqH P.ctx I) ?_ ?_ ?_
      · rw [hK _ hcl']; exact Conv.Serves.refl _
      · intro g' hg'
        rw [hK _ hg']; exact Conv.Serves.refl _
      · intro b hb s hs n as hcall
        have hi := hSyn_call.mp hcall
        have hb' := List.any_eq_false.mp hnc b hb
        have hs' := List.any_eq_false.mp (Bool.eq_false_iff.mpr hb') s hs
        simp only [hi] at hs'
        simpa using hs'


/-! ## The callers call the clones -/

/-- **The callers call the clones**: the section with its callers as they were is refined by the section, when each caller is
    its rewrite and each clone is a site. -/
theorem sec_rewrite {S' : HSection} {callers : List HFunc} {cs : List Site}
    (hsites : ∀ q ∈ cs, SiteSpec (S'.update callers).module.func? q)
    (hcalls : ∀ c ∈ callers, S'.module.func? c.name = some (rwFunc cs c)) :
    H.SecRefines (S'.update callers) S' := by
  refine secRefinesH_of_conv (S := S'.update callers) (S' := S') (c' := S'.ctx) (c := S'.ctx) rfl rfl
    (R := fun I => Rel2.eqH S'.ctx S'.ctx I) (K := fun I _ => Conv.id (Rel2.eqH S'.ctx S'.ctx I)) (fun _ _ => ()) ?_ ?_ rfl ?_
  · intro I w
    exact ⟨.nil, rfl⟩
  · intro I out out₀ hh
    have : out = out₀ := hh
    subst this
    exact H.OutRefines.refl _
  · intro g f' hg
    right
    have hname : f'.name = g := by simpa using List.find?_some hg
    subst hname
    have hup : (S'.update callers).module.func? f'.name = some ((callers.find? (·.name == f'.name)).getD f') := by
      simp only [HSection.update, HModule.update_func?, hg, Option.map_some]
    cases hf : callers.find? (·.name == f'.name) with
    | none =>
      rw [hf] at hup
      refine ⟨f', hup, fun I => ?_⟩
      exact funcSimConv_refl (G := fun _ => True) (fundEqH S'.ctx I) (Conv.Serves.refl _) (fun _ _ => Conv.Serves.refl _)
        (fun _ _ _ _ _ _ _ => trivial)
    | some c =>
      rw [hf] at hup
      have hmem := List.mem_of_find?_eq_some hf
      have hcn : c.name = f'.name := by simpa using List.find?_some hf
      have hfe : f' = rwFunc cs c := by
        have := hcalls c hmem
        rw [hcn, hg] at this
        exact Option.some.inj this
      refine ⟨c, hup, fun I => ?_⟩
      have hCL : CLhyp (ExecFunc (HLang S'.ctx I) (S'.update callers).module.func?) cs := clhyp_exec hsites
      intro C' hC ρ cl o' hpre hx
      obtain ⟨o, ho, hr⟩ := funcSimConv_refl (G := fun _ => True) (fundEqH S'.ctx I)
        (K := fun _ => Conv.id (Rel2.eqH S'.ctx S'.ctx I)) (g := f'.name)
        (C := ExecFunc (HLang S'.ctx I) (S'.update callers).module.func?) (f := f')
        (Conv.Serves.refl _) (fun _ _ => Conv.Serves.refl _) (fun _ _ _ _ _ _ _ => trivial) C' hC ρ cl o' hpre hx
      rw [hfe] at ho
      exact ⟨o, execFunc_rw hCL ho, hr⟩

/-! ## The check -/

/-- A section: every clone is a site of `P`, the callers' texts are their rewrites, no function that is no clone calls a clone,
    and the entry is no clone. -/
def secCheck (S' : HSection) (cl : List Clone.Fn) (callers : List HFunc) : Bool :=
  match cl.mapM (siteOf (S'.update callers)) with
  | none => false
  | some cs =>
    callers.all (fun c => decide (S'.module.func? c.name = some (rwFunc cs c))) &&
    (S'.update callers).module.funcs.all (fun g => cl.any (·.name == g.name) || !callsAny cl g) &&
    !(cl.any (·.name == S'.entry))

theorem secCheck_sound {S' : HSection} {cl : List Clone.Fn} {callers : List HFunc}
    (h : secCheck S' cl callers = true) : H.SecRefines (Clone.removeFuncs (S'.update callers) cl) S' := by
  unfold secCheck at h
  split at h
  · cases h
  · next cs hcs =>
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨hcalls, hscan⟩, hentry⟩ := h
    refine (sec_remove (S'.update callers) cl ?_ hentry).trans (sec_rewrite (cs := cs) ?_ hcalls)
    · intro g hg hgc
      have := hscan g hg
      simpa [hgc] using this
    · intro q hq
      obtain ⟨cl', -, hs⟩ := mapM_mem hcs q hq
      exact siteSpec_of hs

/-- The object `h'` with the callers as they were put back and the clones removed is refined by `h'`. -/
def checkUpdate (h' : H.Object) (a : Clone.Added) (init runtime : List HFunc) : Bool :=
  secCheck h'.init a.init init && secCheck h'.runtime a.runtime runtime

theorem checkUpdate_sound {h' : H.Object} {a : Clone.Added} {init runtime : List HFunc}
    (h : checkUpdate h' a init runtime = true) :
    ObjRefines (a.before ⟨h'.init.update init, h'.runtime.update runtime⟩) h' := by
  simp only [checkUpdate, Bool.and_eq_true] at h
  exact ObjRefines.of_secs (secCheck_sound h.1) (secCheck_sound h.2)


/-- Why a section is refused: the first clone that is no site, caller that is no rewrite, function that calls a clone, or the
    entry that is one. -/
def whySec (S' : HSection) (cl : List Clone.Fn) (callers : List HFunc) : Option String :=
  match cl.mapM (siteOf (S'.update callers)) with
  | none => cl.findSome? fun q =>
      if (siteOf (S'.update callers) q).isNone then
        some s!"{q.name}: not the clone of {q.orig} that reads a `const.ref` for its parameter {q.arg}"
      else none
  | some cs =>
    (callers.findSome? fun c =>
      if decide (S'.module.func? c.name = some (rwFunc cs c)) then none
      else some s!"{c.name}: not the caller as it was with its static calls of the clones' originals rewritten to the clones") <|>
    ((S'.update callers).module.funcs.findSome? fun g =>
      if cl.any (·.name == g.name) || !callsAny cl g then none else some s!"{g.name}: calls a clone") <|>
    (if cl.any (·.name == S'.entry) then some s!"{S'.entry}: the entry is a clone" else none)

/-- Why `checkUpdate` refuses: the section and the reason. -/
def whyUpdate (h' : H.Object) (a : Clone.Added) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init a.init init).map ("init", ·)) <|> ((whySec h'.runtime a.runtime runtime).map ("runtime", ·))

end sim

end Fe.Sonatina.Stage3.Place.ConstRef
