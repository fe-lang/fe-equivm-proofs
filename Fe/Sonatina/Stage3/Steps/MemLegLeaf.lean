import Fe.Sonatina.Stage3.Steps.MemLegSlot

/-!
# `extract_value` and the aggregate `mstore` (`s3/memleg`)

`extract_step`: the output loads the field from the slot (`loadStmts_run`); the slot's cells are
those of values related to the aggregate's fields (`ContAt`).

`store_step`: the output stores the fields at the destination (`storeAll_run`) when the input's
`mstore` of the aggregate resolves.  The output's run of the first `gep` gives the destination's
value (`exec_storeAll_base`); related states resolve both or neither (`StRel.range_rel`); an input
that does not resolve is `ub`, which excuses the output.  The offsets the window adds do not wrap
(`NoWrap`, the one place the bound is used).
-/

namespace Fe.Sonatina.Stage3.Place.MemLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

theorem Spec.ren_nodup {structs : List (String × List Ty)} {f f' : HFunc} {m : LegMap}
    {geps : List Nat} (G : Spec structs f f' m geps) : (m.ren.map (·.2)).Nodup :=
  (List.nodup_append.mp G.new_nodup).2.1

section leaf

variable {c : H.Ctx} {I : ExecutionEnv} {structs : List (String × List Ty)} {f f' : HFunc}
  {m : LegMap} {geps : List Nat}

/-! ## The first `gep` of a window -/

/-- A `gep` of a base is stuck, or has a value for it. -/
theorem stepInst_gep_shape (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State) (T : Ty)
    (base : Operand) (idxs : List Operand) :
    (∃ vals st₂ b, H.stepInst c I e st (.gep (.ptr T) base idxs) = .ok vals st₂ ∧
      H.evalOp e base = some b) ∨
    ∃ msg, H.stepInst c I e st (.gep (.ptr T) base idxs) = .stuck msg := by
  rcases hb : H.evalOp e base with _ | b
  · right
    simp [H.stepInst, hb]
  · rcases hi : idxs.mapM (H.evalOp e) with _ | is
    · right
      simp [H.stepInst, hb, hi]
    · by_cases hs : (b.isScalar && is.all H.Val.isScalar) = true
      · rcases hg : gepOffset c.structs st.word (.ptr T) is with _ | off
        · right
          simp [H.stepInst, hb, hi, hs, hg]
        · left
          cases b with
          | ptr d o =>
            exact ⟨[.ptr d ((o + off) % 2 ^ 256)], st, .ptr d o,
              by simp [H.stepInst, hb, hi, hs, hg], rfl⟩
          | int bits n =>
            exact ⟨[.int 256 ((n + off) % 2 ^ 256)], st, .int bits n,
              by simp [H.stepInst, hb, hi, hs, hg], rfl⟩
          | agg vs => simp [H.Val.isScalar] at hs
      · right
        simp [H.stepInst, hb, hi, hs]

/-- The run of the leaf stores starts with a `gep` of the base, which has a value. -/
theorem exec_storeAll_base {C : CallRel (HLang c I)} {T : Ty} {base : Operand} {j : Nat} {τ : Ty}
    {τs : List Ty} {g : Nat} {gs : List Nat} {o : Operand} {os : List Operand}
    {rest : List HStmt} {e : HEnv} {st : H.State} {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C e (storeAll T base j (g :: gs) (τ :: τs) (o :: os) ++ rest) st
      o') : ∃ x, H.evalOp e base = some x := by
  have hl : storeAll T base j (g :: gs) (τ :: τs) (o :: os) ++ rest =
      ⟨[(g, .ptr τ)], .gep (.ptr T) base [.imm 64 0, .imm 64 j]⟩ ::
        (⟨[], .base (.mstore (.var g) o τ)⟩ :: (storeAll T base (j + 1) gs τs os ++ rest)) := by
    simp [storeAll, storeStmts]
  rw [hl] at h
  have hshape := stepInst_gep_shape c I e st T base [.imm 64 0, .imm 64 j]
  rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, -, -⟩ | ⟨x, hs, -⟩ |
      ⟨g', as, vs, rs, st₁, e₁, hi, -⟩ | ⟨g', as, vs, x, hi, -⟩
  · cases hs with
    | ok hi =>
      have hi' : H.stepInst c I e st (.gep (.ptr T) base [.imm 64 0, .imm 64 j]) = .ok _ _ := hi
      rcases hshape with ⟨vals, st₂, b, -, hb⟩ | ⟨msg, hmsg⟩
      · exact ⟨b, hb⟩
      · rw [hmsg] at hi'
        cases hi'
    | alloca hsx => simp at hsx
    | malloc hsx => simp at hsx
  · cases hs with
    | exit hi =>
      have hi' : H.stepInst c I e st (.gep (.ptr T) base [.imm 64 0, .imm 64 j]) = .exit _ := hi
      rcases hshape with ⟨vals, st₂, b, hok, -⟩ | ⟨msg, hmsg⟩
      · rw [hok] at hi'
        cases hi'
      · rw [hmsg] at hi'
        cases hi'
    | ub hi =>
      have hi' : H.stepInst c I e st (.gep (.ptr T) base [.imm 64 0, .imm 64 j]) = .ub := hi
      rcases hshape with ⟨vals, st₂, b, hok, -⟩ | ⟨msg, hmsg⟩
      · rw [hok] at hi'
        cases hi'
      · rw [hmsg] at hi'
        cases hi'
    | exhausted hsx => simp at hsx
  · simp at hi
  · simp at hi

/-- A value operand of the input has a scalar value. -/
theorem valueOp_scalar {f : HFunc} {structs : List (String × List Ty)} {e : HEnv} {dst : Operand}
    (hvd : valueOp f.decls dst = true) (hok : OperandOk f structs e dst) :
    ∃ x, H.evalOp e dst = some x ∧ x.isScalar = true := by
  obtain ⟨x, hx, hty⟩ := hok
  refine ⟨x, hx, ?_⟩
  cases dst with
  | var y =>
    rcases hl : f.decls.lookup y with _ | ty
    · simp [valueOp, hl] at hvd
    · simp only [valueOp, hl, Option.any_some] at hvd
      have hfit := hty y ty rfl (decl_of_lookup hl)
      rw [H.Val.fitsIn_eq_fits_of_value hvd] at hfit
      exact H.Val.isScalar_of_fits hfit
  | imm bb nn =>
    simp only [H.evalOp, Option.some.injEq] at hx
    subst hx
    rfl

/-! ## `extract_value` -/

theorem extract_step (G : Spec structs f f' m geps) (hc : c.structs = structs)
    {C' C : CallRel (HLang c I)} {b k : Nat} {blk : HBlock} {v : Nat} {τ : Ty} {a j : Nat}
    {T : Ty} {os : List Operand} {fs : List Ty} {sl g l : Nat} {body' rest' : List HStmt}
    (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some ⟨[(v, τ)], .extractConst (.var a) j⟩)
    (hlk : (aggTable f).lookup a = some (T, os)) (hso : m.slotOf.lookup a = some sl)
    (hbody : body' = loadStmts T sl j g l τ ++ rest') (hmk : makeOk structs f.decls T os = some fs)
    (hfj : fs[j]? = some τ) (hsl : m.slots.lookup sl = some T) (hren : m.ren.lookup v = some l)
    (hg : g ∈ geps) {w : InjW} {e' e : HEnv} {st' st : H.State}
    (hinv : Inv c f m w b k e' e st' st) {o' : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C' e' body' st' o') :
    StepOut C' C f m b k ⟨[(v, τ)], .extractConst (.var a) j⟩ w e st rest' o' := by
  subst hc
  obtain ⟨hfld, -, hne, hval, -, hsize, hoff⟩ := aggFields_spec (makeOk_spec hmk).1
  have hdom : DomAt f.skel f.dom b k a :=
    ops_domAt G.hP hb hinv.reach hs (.var a) (by simp [HInst.args, HInst.skel, Inst.args]) a rfl
  obtain ⟨vs, -, -, hea, -, hfit, -, -⟩ := hinv.virt a T os hlk hdom
  obtain ⟨b₀, vs', vs₂, hep, hea₂, hrel, hcells⟩ := hinv.cont a T os sl hlk hso hdom
  have hv₂ : vs = vs₂ := by
    rw [hea] at hea₂
    simpa using hea₂
  rw [← hv₂] at hrel
  have hfe : H.Val.fitsEach c.structs vs fs = true := by
    simpa only [H.Val.fitsIn, hfld] using hfit
  obtain ⟨vj, hvj, hfitj⟩ := fitsEach_get hfe hfj
  obtain ⟨v', hv', hr'⟩ := valsRel_get hrel hvj
  have hτ : Ty.value τ = true := hval τ (List.mem_of_getElem? hfj)
  have hfits : v'.fits τ = true := by
    rw [ValRel.fits_eq hr' τ, ← H.Val.fitsIn_eq_fits_of_value (structs := c.structs) hτ]
    exact hfitj
  obtain ⟨hj, hvj'⟩ := List.getElem?_eq_some_iff.mp hv'
  obtain ⟨b₁, blk₁, n, hep₁, hbl, hn, hsz, hbs, hlt, hum, hpr, hdist⟩ :=
    hinv.slots (sl, T) (Steps.mem_of_lookup hsl)
  have hbb : b₀ = b₁ := by
    rw [hep] at hep₁
    simpa using hep₁
  have hn' : n = 32 * fs.length := by
    have h1 : H.sizeOf c.structs sizeFuel T = some n := hn
    rw [hsize] at h1
    exact (Option.some.inj h1).symm
  have hjf : j < fs.length := (List.getElem?_eq_some_iff.mp hfj).1
  have hcl : st'.cellsAt b₁ (32 * j) 32 = v'.cells := by
    rw [← hbb, hcells j hj, hvj']
  rw [hbody] at h
  have hrest := loadStmts_run (c := c) (I := I) (C := C') (T := T) (g := g) (l := l) (b' := b₁)
    (j := j) (τ := τ) (v := v') (blk := blk₁) hep₁ (hoff j hjf) (by omega) hbl (by omega) hcl
    hfits hτ h
  have hst : HStep c I e st ⟨[(v, τ)], .extractConst (.var a) j⟩ (.ok [vj] st) :=
    .ok (stepInst_extractConst c I e st hea hvj)
  have hbd : H.bindVals c.structs e [(v, τ)] [vj] = some (e.insert v vj) := bindVals_one hfitj
  have hlmem : l ∈ m.ren.map (·.2) :=
    List.mem_map_of_mem (f := (·.2)) (Steps.mem_of_lookup hren)
  have hvD : v ∉ (aggTable f).map (·.1) := fun hv =>
    (List.nodup_append.mp G.D_nodup).2.2 v hv v
      (List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hren)) rfl
  have hX : ∀ x ∈ [g, l], x ∉ f.ids := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact G.gep_notK hg
    · rw [List.mem_singleton.mp hx]
      exact G.load_notK hlmem
  have hea' : ∀ x, x ∉ [g, l] →
      ((e'.insert g (.ptr b₁ (32 * j))).insert l v')[x]? = e'[x]? := by
    intro x hx
    have h1 : l ≠ x := fun h => hx (by simp [h])
    have h2 : g ≠ x := fun h => hx (by simp [h])
    rw [insert_get, ite_eq_right h1, insert_get, ite_eq_right h2]
  have hsl' : ∀ p ∈ m.slots, ((e'.insert g (.ptr b₁ (32 * j))).insert l v')[p.1]? = e'[p.1]? := by
    intro p hp
    refine hea' _ (fun hx => ?_)
    have hpm : p.1 ∈ m.slots.map (·.1) := List.mem_map_of_mem (f := (·.1)) hp
    rcases List.mem_cons.mp hx with hx | hx
    · exact G.gep_ne_slot hg (hx ▸ hpm) rfl
    · exact G.slot_ne_load (List.mem_singleton.mp hx ▸ hpm) hlmem rfl
  have henv : EnvM f.ids (S11a.renId m.ren) w.inj
      ((e'.insert g (.ptr b₁ (32 * j))).insert l v') (e.insert v vj) := by
    intro k' hk' x hx
    by_cases hkv : k' = v
    · rw [hkv, S11a.renId_some hren, insert_get, ite_eq_left rfl] at hx
      refine ⟨vj, by rw [hkv, insert_get, ite_eq_left rfl], ?_⟩
      rw [← Option.some.inj hx]
      exact hr'
    · have hkl : S11a.renId m.ren k' ≠ l := by
        intro hh
        rcases hlk' : m.ren.lookup k' with _ | l₂
        · rw [S11a.renId_none hlk'] at hh
          exact G.load_notK hlmem (by rw [← hh]; exact hk')
        · rw [S11a.renId_some hlk'] at hh
          rw [hh] at hlk'
          exact hkv (lookup_inj G.ren_nodup hlk' hren)
      rw [hea' _ (fun hx' => by
        rcases List.mem_cons.mp hx' with hx' | hx'
        · exact G.ren_ne_gep hk' hg hx'
        · exact hkl (List.mem_singleton.mp hx'))] at hx
      obtain ⟨v₂, hv₂, hrr⟩ := hinv.env k' hk' x hx
      refine ⟨v₂, ?_, hrr⟩
      rw [insert_get, ite_eq_right (Ne.symm hkv)]
      exact hv₂
  have hinv₁ : Inv c f m w b (k + 1) ((e'.insert g (.ptr b₁ (32 * j))).insert l v')
      (e.insert v vj) st' st := by
    refine inv_next G hb hs hinv (InjW.le_refl w) hinv.stw henv
      (noAgg_frame hX hea' hinv.noAgg) (point_succ G.hP hb hs hinv.pt hbd)
      (slots_frame hinv.slots hsl' fun _ blk₂ h₂ => ⟨blk₂, h₂, rfl, rfl⟩) ?_ hsl'
      (fun _ _ _ _ _ _ _ _ _ => rfl) ?_ ?_
    · intro x hx
      have hvx : v ≠ x := fun h => hx (by simp [h])
      rw [insert_get, ite_eq_right hvx]
    · intro a₂ T₂ os₂ hlk₂ hdom₂ ha₂
      have haa : a₂ = v := by simpa using ha₂
      exact absurd (haa ▸ List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlk₂)) hvD
    · intro a₂ T₂ os₂ sl₂ hlk₂ hso₂ hdom₂ ha₂
      have haa : a₂ = v := by simpa using ha₂
      exact absurd (haa ▸ List.mem_map_of_mem (f := (·.1)) (Steps.mem_of_lookup hlk₂)) hvD
  exact .inl ⟨[vj], e.insert v vj, _, w, st', st, InjW.le_refl w, hst, hbd, hinv₁, hrest⟩

end leaf

end Fe.Sonatina.Stage3.Place.MemLeg
