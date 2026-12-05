import Fe.Sonatina.Stage3.Steps.ConstDataGood
import Fe.Sonatina.Cfg.ConvInjWBefore

/-!
# The by-value load of a constant aggregate, copied into an object (`s3/constdata`, `A2b`)

`obj.alloc T; obj.materialize.stack a; (evm_code_size; evm_code_copy p z n | evm_code_copy p addr n); obj.load a`: the input's
`const.load` of an aggregate.  The object is the output's alone (`StRelW.allocObj_left`: no block of the input maps to it, and nothing
of the input reads it); the copy writes the constant's words into all of it, so `obj.load` gives the constant, the value the input's
`const.load` gives.  `exec_objAlloc_materialize` is the run of the first two statements, `copyLoad_run` the run of the copy and the load,
`alloc_sim` the simulation.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a

/-! ## What the output's statements do -/

theorem ins_ne {e : HEnv} {g x : Nat} {v : H.Val} (h : g ≠ x) : (e.insert g v)[x]? = e[x]? := by
  rw [insert_get, if_neg h]

theorem ins_eq {e : HEnv} {g : Nat} {v : H.Val} : (e.insert g v)[g]? = some v := by
  rw [insert_get, if_pos rfl]

section run

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

theorem stepInst_objLoad_agg {e : HEnv} {σ : H.State} {ty : Ty} {a b n : Nat} {v₀ : H.Val}
    (he : e[a]? = some (.ptr b 0)) (hht : Ty.hType c.structs sizeFuel ty = true) (hsz : H.sizeOf c.structs sizeFuel ty = some n)
    (hr : σ.range (.ptr b 0) n = some (.at b 0)) (hw : (σ.cellsAt b 0 n).all MByte.written = true)
    (hl : σ.loadTy c.structs b sizeFuel 0 ty = some (v₀, n)) :
    H.stepInst c I e σ (.objLoad ty (.var a)) = .ok [v₀] σ := by
  simp [H.stepInst, H.evalOp, he, H.Val.isScalar, hht, hsz, hr, hw, hl]

/-- `a = obj.alloc T; p = obj.materialize.stack a`: a new object, `a` and `p` its pointer. -/
theorem exec_objAlloc_materialize {e : HEnv} {a p : Nat} {ty : Ty} {rest : List HStmt} {st : H.State}
    {o : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C e
      (⟨[(a, .objRef ty)], .objAlloc ty⟩ :: ⟨[(p, .ptr ty)], .objMaterializeStack ty (.var a)⟩ :: rest) st o) :
    ∃ n addr fresh, H.sizeOf c.structs H.sizeFuel ty = some n ∧ H.AddrOk addr n ∧ fresh.length = n ∧
      ExecBodyO (HLang c I) C ((e.insert a (.ptr st.blocks.size 0)).insert p (.ptr st.blocks.size 0)) rest
        (st.allocObj n addr fresh) o := by
  rcases execBody_cons (c := c) (I := I) (C := C) (by simp) h with ⟨vs, st₁, e₁, hs, hb, hr⟩ | ⟨x, hs, rfl⟩
  · cases hs with
    | ok hi => simp [H.stepInst] at hi
    | alloca hs' => simp at hs'
    | malloc hs' => simp at hs'
    | @objAlloc env₀ ty₀ n addr fresh hs' hn ha hf =>
      simp only [HInst.objAlloc.injEq] at hs'
      subst hs'
      have hb' : H.bindVals c.structs e [(a, .objRef ty)] [.ptr st.blocks.size 0] = some e₁ := hb
      rw [bindVals_single _ _ _ _ _ (by simp [H.Val.fits])] at hb'
      cases hb'
      have hev : (e.insert a (.ptr st.blocks.size 0))[a]? = some (.ptr st.blocks.size 0) := by simp [insert_get]
      obtain ⟨vals, st₂, e₂, hi, hbd, hrest⟩ := exec_stmt_ok (c := c) (I := I) (C := C) (by simp) (by simp) (by simp)
        (.inl ⟨_, _, stepInst_materialize (c := c) (I := I) (e.insert a (.ptr st.blocks.size 0)) (st.allocObj n addr fresh)
          (ty := ty) (a := .var a) hev⟩) hr
      rw [stepInst_materialize (c := c) (I := I) _ _ (ty := ty) (a := .var a) hev] at hi
      simp only [IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have hbd' : H.bindVals c.structs _ [(p, .ptr ty)] [.ptr st.blocks.size 0] = some e₂ := hbd
      rw [bindVals_single _ _ _ _ _ (by simp [H.Val.fits])] at hbd'
      cases hbd'
      exact ⟨n, addr, fresh, hn, ha, hf, hrest⟩
  · cases hs with
    | exit hi => simp [H.stepInst] at hi
    | ub hi => simp [H.stepInst] at hi
    | exhausted hs' => simp at hs'

/-- The copy of the code into the new object and the load of the whole object: the load gives the constant. -/
theorem copyLoad_run {E : HEnv} {σ₀ : H.State} {n addr : Nat} {fresh : List UInt8} {a p d' m : Nat} {ty : Ty} {addrOp : Operand}
    {rest : List HStmt} {v₀ : H.Val} {leaf : List UInt8} {o : BOut H.Val H.State H.Outcome}
    (hn : H.sizeOf c.structs sizeFuel ty = some n) (hn0 : n ≠ 0) (hok : H.AddrOk addr n) (hfl : fresh.length = n)
    (hea : E[a]? = some (.ptr σ₀.blocks.size 0)) (hep : E[p]? = some (.ptr σ₀.blocks.size 0))
    (hadd : H.evalOp E addrOp = some (.int 256 m)) (hht : Ty.hType c.structs sizeFuel ty = true) (hfit : v₀.fitsIn c.structs ty = true)
    (hleaf : (I.code.readWithPadding m n).data.toList = leaf) (hcells : v₀.cells = leaf.map MByte.byte)
    (h : ExecBodyO (HLang c I) C E
      (⟨[], .base (.evm .codeCopy [.var p, addrOp, .imm 256 n])⟩ :: ⟨[(d', ty)], .objLoad ty (.var a)⟩ :: rest)
      (σ₀.allocObj n addr fresh) o) :
    ExecBodyO (HLang c I) C (E.insert d' v₀) rest ((σ₀.allocObj n addr fresh).write (.at σ₀.blocks.size 0) v₀.cells) o := by
  have hbl : (σ₀.allocObj n addr fresh).blocks[σ₀.blocks.size]? =
      some ⟨n, (fresh.map MByte.unw).toArray, addr, .obj⟩ := by
    simp [H.allocObj_get?]
  have hb : σ₀.blocks.size < (σ₀.allocObj n addr fresh).blocks.size := by simp [H.allocObj_size]
  have hbsz : (σ₀.allocObj n addr fresh).blocks[σ₀.blocks.size].bytes.size = n := by
    have h1 : (σ₀.allocObj n addr fresh).blocks[σ₀.blocks.size] = ⟨n, (fresh.map MByte.unw).toArray, addr, .obj⟩ := by
      have := hbl
      rw [Array.getElem?_eq_getElem hb] at this
      exact Option.some.inj this
    rw [h1]
    simp [hfl]
  have hrange : (σ₀.allocObj n addr fresh).range (.ptr σ₀.blocks.size 0) n = some (.at σ₀.blocks.size 0) :=
    S11a.range_ptr hbl rfl hn0 (by show 0 + n ≤ n; omega) (by have := hok.2; omega)
  have hd : H.evalOp E (.var p) = some (.ptr σ₀.blocks.size 0) := hep
  have hstepO := stepInst_codeCopyN (c := c) (I := I) E (σ₀.allocObj n addr fresh) (n := n) hd rfl hadd rfl
  rw [hrange] at hstepO
  obtain ⟨vals, σ₁, e₁, hi, hbd, hrest⟩ := exec_stmt_ok (c := c) (I := I) (C := C)
    (s := ⟨[], .base (.evm .codeCopy [.var p, addrOp, .imm 256 n])⟩) (by simp) (by simp) (by simp)
    (.inl ⟨_, _, hstepO⟩) h
  rw [hstepO] at hi
  simp only [IRes.ok.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  have he₁ : e₁ = E := by
    simp only [H.bindVals] at hbd
    exact (Option.some.inj hbd).symm
  subst e₁
  have hword : (σ₀.allocObj n addr fresh).word (.int 256 m) = m := by simp [H.State.word, H.Val.word]
  have hσw : (σ₀.allocObj n addr fresh).writeBytes (.at σ₀.blocks.size 0)
      (I.code.readWithPadding ((σ₀.allocObj n addr fresh).word (.int 256 m)) n) =
      (σ₀.allocObj n addr fresh).write (.at σ₀.blocks.size 0) v₀.cells := by
    rw [hword, H.State.writeBytes, hcells, ← hleaf, Reasoning.Theory.byteArray_toList_eq]
  rw [hσw] at hrest
  have hcl : v₀.cells.length = n := Val.fitsIn_cells_length c.structs sizeFuel ty v₀ n hht hn hfit
  have hcellsAt : ((σ₀.allocObj n addr fresh).write (.at σ₀.blocks.size 0) v₀.cells).cellsAt σ₀.blocks.size 0 n = v₀.cells := by
    have := cellsAt_write_slice (σ₀.allocObj n addr fresh) hb v₀.cells (o₀ := 0) (by omega) (i := 0) (len := n) (by omega)
    simpa [List.take_of_length_le (le_of_eq hcl)] using this
  have hw : (((σ₀.allocObj n addr fresh).write (.at σ₀.blocks.size 0) v₀.cells).cellsAt σ₀.blocks.size 0 n).all MByte.written = true := by
    rw [hcellsAt, hcells]
    simp [List.all_map, Function.comp_def, MByte.written]
  have hl : ((σ₀.allocObj n addr fresh).write (.at σ₀.blocks.size 0) v₀.cells).loadTy c.structs σ₀.blocks.size sizeFuel 0 ty =
      some (v₀, n) := by
    have := State.loadTy_write c.structs (σ₀.allocObj n addr fresh) (o₀ := 0) hb sizeFuel ty v₀ n hht hn hfit [] []
      (by simp only [List.append_nil, List.nil_append, Nat.zero_add]; omega)
    simpa using this
  have hr2 : ((σ₀.allocObj n addr fresh).write (.at σ₀.blocks.size 0) v₀.cells).range (.ptr σ₀.blocks.size 0) n =
      some (.at σ₀.blocks.size 0) := by
    rw [range_write]; exact hrange
  have hld := stepInst_objLoad_agg (c := c) (I := I) (e := E) (a := a) (v₀ := v₀) hea hht hn hr2 hw hl
  obtain ⟨vals', σ₂, e₂, hi', hbd', hrest'⟩ := exec_stmt_ok (c := c) (I := I) (C := C)
    (s := ⟨[(d', ty)], .objLoad ty (.var a)⟩) (by simp) (by simp) (by simp) (.inl ⟨_, _, hld⟩) hrest
  rw [hld] at hi'
  simp only [IRes.ok.injEq] at hi'
  obtain ⟨rfl, rfl⟩ := hi'
  have hbd'' : H.bindVals c.structs E [(d', ty)] [v₀] = some e₂ := hbd'
  rw [bindVals_single_fitsIn hfit] at hbd''
  cases hbd''
  exact hrest'

end run

/-! ## The simulation -/

section sim

variable {fx : Fx} {S' : HSection} {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang S'.ctx I)} {S st st' : St}

/-- The relation after the window: the output's ids `N` are new, `d` is renamed to the output's `d'`, which holds the constant. -/
theorem alloc_inv {d d' : Nat} {N : List Nat} {v₀ : H.Val} {ρ : InjW} {e' e e'₁ : HEnv} {σ' σ σ'₁ : H.State}
    (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st) (hagn : S.agg.lookup d = none) (hN : ∀ y ∈ N, fx.fresh y = true)
    (hNnew : ∀ y ∈ N, y ∉ st.ids) (hNtag : ∀ y ∈ N, (y, d) ∈ S.owned) (hsub : S.sub.lookup d = some (.var d'))
    (hd' : e'₁[d']? = some v₀) (hrel : ValRel ρ.inj v₀ v₀) (hag : ∀ y, y ∉ N → e'₁[y]? = e'[y]?)
    (hσ : StRelW ρ σ'₁ σ) (hext : σ'.Ext σ'₁) (hl : st'.lin = st.lin) (hfz : st'.fz = st.fz) (hloc : st'.loc = st.loc) :
    Inv fx S'.ctx c S st' ρ e'₁ (e.insert d v₀) σ'₁ σ :=
  (Inv.sub_window (N := N) (key := d) (r := .var d') hinv hok.final hN hNtag hag hsub
    (fun v'' hv'' => by
      simp only [H.evalOp, hd', Option.some.injEq] at hv''
      subst hv''
      exact hrel)
    (InjW.le_refl ρ) hσ
    (LinInv.of_agree hinv.lin (fun k hk => hag k fun hkN => hNnew k hkN (hok.linOwned k hk))
      (fun q hq => hag q fun hqN => by
        have := hN q hqN
        rw [hok.fzFresh q hq] at this
        cases this)
      (fun q hq v hv => hinv.word_stable hext (hok.fzFresh q hq) v hv))
    hok.fzFresh hext (fun ty o ha => by rw [hagn] at ha; cases ha)).lin_eq hl hfz hloc

/-- The output's run of the window ended in the state with the new object written, and `d'` bound to the constant: the step of the
    input (`const.load` is `ok`) and the relation after it. -/
theorem alloc_finish {x d d' : Nat} {ty : Ty} {N : List Nat} {v₀ : H.Val} {n addr : Nat} {fresh : List UInt8} {E : HEnv}
    {rest : List HStmt} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State} {o' : BOut H.Val H.State H.Outcome}
    (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st) (hokn : WalkOk fx S st') (hagn : S.agg.lookup d = none)
    (hstep : H.stepInst c I e σ (.constLoad ty (.var x)) = .ok [v₀] σ) (hfits : v₀.fitsIn c.structs ty = true)
    (hrel : ValRel ρ.inj v₀ v₀) (hN : ∀ y ∈ N, fx.fresh y = true) (hNnew : ∀ y ∈ N, y ∉ st.ids)
    (hNtag : ∀ y ∈ N, (y, d) ∈ S.owned) (hsub : S.sub.lookup d = some (.var d')) (hd'N : d' ∈ N)
    (hag : ∀ y, y ∉ N → E[y]? = e'[y]?) (hl : st'.lin = st.lin) (hfz : st'.fz = st.fz) (hloc : st'.loc = st.loc)
    (hrun : ExecBodyO (HLang S'.ctx I) C' (E.insert d' v₀) rest ((σ'.allocObj n addr fresh).write (.at σ'.blocks.size 0) v₀.cells) o') :
    StepOut fx S'.ctx c I C' S st' e σ ⟨[(d, ty)], .constLoad ty (.var x)⟩ ρ rest o' := by
  refine .inr (.inr ⟨[v₀], σ, e.insert d v₀, E.insert d' v₀, ρ, _, .ok hstep, bindVals_single_fitsIn hfits,
    InjW.le_refl ρ, ?_, hrun⟩)
  obtain ⟨hs1, -, hmap, hpriv⟩ := StRelW.allocObj_left hinv.rel n addr fresh
  refine alloc_inv hinv hok hagn hN hNnew hNtag hsub (by simp [insert_get]) hrel (fun y hy => ?_)
    (hs1.write_unmapped_left hmap hpriv 0 _) (((H.State.Ext.refl σ').allocObj n addr fresh).write _ _) hl hfz hloc
  have hyd : d' ≠ y := fun h => hy (h ▸ hd'N)
  rw [insert_get, if_neg hyd]
  exact hag y hy

/-- The by-value load of a constant aggregate copied into a new object, against the input's `const.load` of the constant. -/
theorem alloc_sim {x d : Nat} {ty : Ty} {o : COrigin} {bo rest : List HStmt} {ρ : InjW} {e' e : HEnv} {σ' σ : H.State}
    {o' : BOut H.Val H.State H.Outcome} (hspec : AllocSpec fx st d ty o bo st' rest)
    (hox : st.org.lookup x = some o) (hoty : o.ty = ty) (hg : o.dyn = [] ∨ x ∈ st.loc)
    (hinv : Inv fx S'.ctx c S st ρ e' e σ' σ) (hok : WalkOk fx S st) (hokn : WalkOk fx S st') (hnk : st.newKey d = true)
    (hsg : SecGood S'.ctx c fx.cx) (hcode : ∃ code tail, S'.GlobalsRead code ∧ I.code = code ++ tail) (hfit : fx.cx.allowZeroFill = true → I.code.size < 2 ^ 256)
    (hv : ∃ v, e[x]? = some v) (h : ExecBodyO (HLang S'.ctx I) C' e' bo σ' o') :
    StepOut fx S'.ctx c I C' S st' e σ ⟨[(d, ty)], .constLoad ty (.var x)⟩ ρ rest o' := by
  have hS := hok.orgExt x o hox
  obtain ⟨v, hxv⟩ := hv
  obtain ⟨g, P, hvv, hroot, -, hrel⟩ := hinv.org x o hS hg v hxv
  rw [hoty] at hvv hrel
  subst hvv
  have hcd : Ty.constData c.structs sizeFuel ty = true := by
    have := hok.final.orgData x o hS
    rwa [hsg.cxStructs, hoty] at this
  have hht : Ty.hType S'.ctx.structs sizeFuel ty = true := by
    rw [hsg.structs]; exact constData_hType _ _ _ hcd
  cases hspec with
  | @zero w a p z d' linit rest1 st1 hw hw0 hbo hfa hfp hfz hfd' hcl hzf hleaf hzero =>
    subst hbo
    obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
    subst hst1
    obtain ⟨g0, gl0, hr0, hdyn0, hfind, hpath0, hconv⟩ := staticLeaf_spec hleaf
    obtain ⟨rfl, rfl⟩ := hroot g0 hr0 hdyn0
    have hgl : c.global? g = some gl0 := by rw [H.Ctx.global?, ← hsg.cxGlobals]; exact hfind
    rw [hsg.cxStructs] at hpath0 hconv
    obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp hconv
    have hstep := stepInst_constLoad_ok (I := I) (σ := σ) hxv hcd hgl hpath0 hv₀
    obtain ⟨leaf, hleafE, hcells⟩ := ginitToVal_cells c.structs sizeFuel ty linit v₀ hv₀
    have hw' : words c.structs sizeFuel ty = some w := by rw [← hsg.cxStructs]; exact hw
    have hlen := encodeConstWords_len c.structs sizeFuel sizeFuel ty linit leaf w hleafE le_rfl hw'
    have hbz : leaf = List.replicate (32 * w) 0 :=
      List.eq_replicate_iff.mpr ⟨hlen, encodeConstWords_zero c.structs sizeFuel ty linit leaf hzero hleafE⟩
    have hsz := sizeOf_words c.structs sizeFuel ty w hw'
    have hfits := ginitToVal_fitsIn c.structs sizeFuel ty linit v₀ hv₀
    obtain ⟨n, addr, fresh, hn, hadr, hfl, hrun⟩ := exec_objAlloc_materialize h
    rw [hsg.structs, hsz] at hn
    obtain rfl : n = 32 * w := (Option.some.inj hn).symm
    obtain ⟨vals, σz, E₃, hi, hbd, hrun3⟩ := exec_stmt_ok (c := S'.ctx) (I := I) (C := C')
      (s := ⟨[(z, .int 256)], .base (.evm .codeSize [])⟩) (by simp) (by simp) (by simp)
      (.inl ⟨_, _, stepInst_codeSize (c := S'.ctx) (I := I) _ (σ'.allocObj _ addr fresh)⟩) hrun
    rw [stepInst_codeSize] at hi
    simp only [IRes.ok.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    obtain rfl := bindVals_single_eq hbd
    have hnd := distinct_nodup hdist
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
    obtain ⟨⟨hap, haz, had⟩, ⟨hpz, hpd⟩, hzd⟩ := hnd
    have hmz : I.code.size % 2 ^ 256 = I.code.size := Nat.mod_eq_of_lt (hfit hzf)
    have hbytes : (I.code.readWithPadding (I.code.size % 2 ^ 256) (32 * w)).data.toList = leaf := by
      rw [hmz, hbz]; exact readWithPadding_size_zero I.code (32 * w)
    have hrun4 := copyLoad_run (c := S'.ctx) (I := I) (C := C') (a := a) (p := p) (d' := d') (m := I.code.size % 2 ^ 256)
      (addrOp := .var z) (v₀ := v₀) (leaf := leaf) (by rw [hsg.structs]; exact hsz) (by omega) hadr hfl
      (by rw [ins_ne (Ne.symm haz), ins_ne (Ne.symm hap), ins_eq]) (by rw [ins_ne (Ne.symm hpz), ins_eq])
      (by show (_ : HEnv)[z]? = _; exact ins_eq)
      hht (by rw [hsg.structs]; exact hfits) hbytes hcells hrun3
    have hagn : S.agg.lookup d = none := hokn.aggNone' (op := .var d') (by simp [List.lookup]) hnk rfl
    refine alloc_finish (N := [a, p, z, d']) hinv hok hokn hagn hstep hfits (ginitToVal_valRel _ _ _ _ _ _ hv₀) ?_ hnew
      (fun y hy => hokn.ownedExt (y, d) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> simp))
      (hokn.subExt d (.var d') (by simp [List.lookup])) (by simp) ?_ rfl rfl rfl hrun4
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      exacts [hfa, hfp, hfz, hfd']
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
      rw [ins_ne (Ne.symm hy.2.2.1), ins_ne (Ne.symm hy.2.1), ins_ne (Ne.symm hy.1)]
  | @bulk w a p d' addr exp rest1 st1 hw hw0 hbo hfa hfp hfd' hexp hlin hao hcl =>
    subst hbo
    obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
    subst hst1
    obtain ⟨hlt, gl, hgl, hres⟩ := hrel exp hexp
    cases hpath : evalConstPath c.structs gl.ty gl.init P with
    | oob => exact .inl ⟨.ub, Or.inl rfl, .ub (stepInst_constLoad_oob hxv hcd hgl hpath)⟩
    | invalid => rw [hpath] at hres; exact hres.elim
    | ok ty' init' =>
      rw [hpath] at hres
      obtain ⟨hty', blob, hblob, off, N0, rel, bs, leaf, hsym, hoff, hbs, hsz0, hleafE, hrelN, haddr, hbytes⟩ := hres
      subst hty'
      obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp (ginitToVal_of_encode _ _ _ _ _ hleafE)
      have hstep := stepInst_constLoad_ok (I := I) (σ := σ) hxv hcd hgl hpath hv₀
      obtain ⟨leaf', hleafE', hcells⟩ := ginitToVal_cells c.structs sizeFuel ty' init' v₀ hv₀
      obtain rfl : leaf = leaf' := Option.some.inj (hleafE.symm.trans hleafE')
      have hw' : words c.structs sizeFuel ty' = some w := by rw [← hsg.cxStructs]; exact hw
      have hlen := encodeConstWords_len c.structs sizeFuel sizeFuel ty' init' leaf w hleafE le_rfl hw'
      have hsz := sizeOf_words c.structs sizeFuel ty' w hw'
      have hfits := ginitToVal_fitsIn c.structs sizeFuel ty' init' v₀ hv₀
      obtain ⟨n, addr', fresh, hn, hadr, hfl, hrun⟩ := exec_objAlloc_materialize h
      rw [hsg.structs, hsz] at hn
      obtain rfl : n = 32 * w := (Option.some.inj hn).symm
      have hnd := distinct_nodup hdist
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
      obtain ⟨⟨hap, had⟩, hpd⟩ := hnd
      obtain ⟨y, hay, hy⟩ := scalar_shape hinv hok hS hexp hlin hao
      subst hay
      have hdp : H.evalOp ((e'.insert a (.ptr σ'.blocks.size 0)).insert p (.ptr σ'.blocks.size 0)) (.var p) =
          some (.ptr σ'.blocks.size 0) := by simp [H.evalOp, insert_get]
      obtain ⟨va, hev0, -⟩ := codeCopy_operand (c := S'.ctx) (I := I) (C := C') hdp rfl hrun
      have hya : y ≠ a ∧ y ≠ p := by
        rcases hy with hk | hp'
        · have hy1 := hok.linOwned y hk
          exact ⟨fun h1 => hnew a (by simp) (h1 ▸ hy1), fun h1 => hnew p (by simp) (h1 ▸ hy1)⟩
        · have := hok.final.paramsFresh y hp'
          exact ⟨fun h1 => (by rw [h1, hfa] at this; cases this), fun h1 => (by rw [h1, hfp] at this; cases this)⟩
      have hev : H.evalOp e' (.var y) = some va := by
        have := hev0
        simp only [H.evalOp] at this ⊢
        rw [ins_ne (Ne.symm hya.2), ins_ne (Ne.symm hya.1)] at this
        exact this
      obtain ⟨n_a, hva, hna⟩ := operand_var256 hinv.lin.ok hinv.lin.fresh_rp hinv.lin.params hy hev
      subst hva
      rw [hlin] at hna
      have hrel2 : ConstRel S'.ctx c ty' g P n_a := by rw [hna]; exact hrel exp hexp
      obtain ⟨code, tail, hgr, hI⟩ := hcode
      have hrd := constRel_readWithPadding (code := code) (tail := tail) hgr hrel2 hgl hpath hleafE
      rw [hlen, ← hI] at hrd
      have hrun4 := copyLoad_run (c := S'.ctx) (I := I) (C := C') (a := a) (p := p) (d' := d') (m := n_a)
        (addrOp := .var y) (v₀ := v₀) (leaf := leaf) (by rw [hsg.structs]; exact hsz) (by omega) hadr hfl
        (by rw [ins_ne (Ne.symm hap), ins_eq]) ins_eq hev0 hht (by rw [hsg.structs]; exact hfits) hrd hcells hrun
      have hagn : S.agg.lookup d = none := hokn.aggNone' (op := .var d') (by simp [List.lookup]) hnk rfl
      refine alloc_finish (N := [a, p, d']) hinv hok hokn hagn hstep hfits (ginitToVal_valRel _ _ _ _ _ _ hv₀) ?_ hnew
        (fun y hy => hokn.ownedExt (y, d) (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl <;> simp))
        (hokn.subExt d (.var d') (by simp [List.lookup])) (by simp) ?_ rfl rfl rfl hrun4
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        exacts [hfa, hfp, hfd']
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        rw [ins_ne (Ne.symm hy.2.1), ins_ne (Ne.symm hy.1)]

end sim

end Fe.Sonatina.Stage3.Place.ConstData
