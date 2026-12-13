import Fe.Sonatina.Stage3.Steps.ObjSplitCheck
import Fe.Sonatina.Stage3.Steps.ObjLs
import Fe.Sonatina.Stage3.Steps.LsCoverSim

/-!
# Aggregate store splitting and covered object stores (`object_load_store`)

`ObjSplit` extends `ObjLs` with two composable hops before dead write-only stores (`LsDead`) and dead code (`AdceNorm`):

1. **Aggregate store splitting (`splitOk`, `splitSim`, at `Rel.eqSub`):**
   Replaces `obj.store T ptr (.var m)` (where `m` is defined by `agg.make T [.op v_0, ..., .op v_{n-1}]` for an aggregate
   `hType` `T` of positive size) with the `n` per-field pairs
   `p_i = obj.proj T ptr [i.i256]; obj.store ft_i (.var p_i) v_i` with fresh ids `p_i ∉ f.ids`.
2. **Hops 1-4 of `ObjLs`** (forwarding `obj.load`/`mload` through `MemAvail` facts and folding planned extracts, `FuncSimV`).
3. **Overwritten / dead-before-exit `obj.store` removal (`LsCover.covOk`, `LsCover.covSim`, `FuncSimV`):**
   Removes per-field `obj.store`s whose bytes are overwritten on every path or exit via a `quietExit` before any read.
4. **Write-only root stores (`LsDead.deadOk`, `Rel.injW`)** and **dead code / dead allocations (`AdceNorm`, `Rel.injLeSub`)**.
-/

namespace Fe.Sonatina.Stage3.Place.ObjSplit

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Cfg.MemAvail (defStmt defMap_defStmt_eq)
open Fe.Sonatina.Cfg.AddFresh (Ext evalOp_ext bindVals_ext bindVals_fresh hstep_ext stepTerm_ext)
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.LsAvail (defStmt_pos)
open Fe.Sonatina.Stage3.Place.LsFacts (ops_dom)
open Fe.Sonatina.Stage3.Place.LsFwd (hType_fieldTys cells_len agg_of_fitsIn)

/-! ## `DefSpec` for `agg.make` with `Val.fitsIn` -/

private def makeSupp (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [_], .aggMake _ _ => true
  | _, _ => false

private theorem makeSupp_inv {s : HStmt} (h : makeSupp s = true) :
    ∃ t ty T args, s.dsts = [(t, ty)] ∧ s.inst = .aggMake T args := by
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨t, ty⟩, _ | ⟨_, _⟩⟩
  · simp [makeSupp] at h
  · cases i with
    | aggMake T args => exact ⟨t, ty, T, args, rfl, rfl⟩
    | _ => simp [makeSupp] at h
  · simp [makeSupp] at h

private theorem mapM_evalAggArg_congr {c : H.Ctx} {e e' : HEnv} :
    ∀ {args : List AggArg}, (∀ a ∈ args, ∀ o, a = .op o → ∀ x ∈ o.ids, e[x]? = e'[x]?) →
      args.mapM (H.evalAggArg c e) = args.mapM (H.evalAggArg c e')
  | [], _ => rfl
  | a :: as, h => by
    have ha : H.evalAggArg c e a = H.evalAggArg c e' a := by
      cases a with
      | zero _ => rfl
      | op o =>
        cases o with
        | imm _ _ => rfl
        | var x =>
          simp only [H.evalAggArg, H.evalOp]
          exact h (.op (.var x)) (List.mem_cons_self ..) (.var x) rfl x (by simp [Operand.ids])
    simp only [List.mapM_cons, ha]
    rw [mapM_evalAggArg_congr fun a' ha' => h a' (List.mem_cons_of_mem _ ha')]

private def makeFitSpec (c : H.Ctx) : DefSpec c where
  supp := makeSupp
  val s e _ := match s.inst with
    | .aggMake T args => (args.mapM (H.evalAggArg c e)).bind fun vs =>
        if H.Val.fitsIn c.structs (.agg vs) T then some (.agg vs) else none
    | _ => none
  Q _ := True
  single {s} h := by
    obtain ⟨t, ty, _, _, hd, -⟩ := makeSupp_inv h
    exact ⟨t, ty, hd⟩
  run {I e st st' s vals} h _ hs := by
    obtain ⟨t, ty, T, args, -, hi⟩ := makeSupp_inv h
    cases hs with
    | ok hx =>
      rw [hi] at hx
      simp only [H.stepInst] at hx
      cases hm : args.mapM (H.evalAggArg c e) with
      | none => simp [hm] at hx
      | some vs =>
        simp only [hm] at hx
        split at hx
        · rename_i h1
          simp only [Bool.and_eq_true] at h1
          simp only [H.IRes.ok.injEq] at hx
          exact ⟨.agg vs, by simp [hi, hm, h1.2], hx.1.symm⟩
        · split at hx
          · rename_i h2
            simp only [Bool.and_eq_true] at h2
            simp only [H.IRes.ok.injEq] at hx
            exact ⟨.agg vs, by simp [hi, hm, h2.2], hx.1.symm⟩
          · cases hx
    | alloca hs' => rw [hi] at hs'; cases hs'
    | objAlloc hs' => rw [hi] at hs'; cases hs'
    | malloc hs' => rw [hi] at hs'; cases hs'
  agree {s e e' _} h hn := by
    obtain ⟨t, ty, T, args, -, hi⟩ := makeSupp_inv h
    simp only [hi]
    have hmap := mapM_evalAggArg_congr (c := c) fun a ha o hao x hx =>
      hn o (by rw [hi]; simp [HInst.ops, List.mem_filterMap]; exact ⟨a, ha, by simp [hao, AggArg.operand?]⟩) x hx
    rw [hmap]
  stab _ _ _ := rfl

private theorem makeFit_stab {c : H.Ctx} {f : HFunc} {b k : Nat} {e : HEnv} {st st' : H.State}
    (hd : DefPoint (makeFitSpec c) f b k e st) : DefPoint (makeFitSpec c) f b k e st' := hd

/-! ## Memory write concatenation and field offsets -/

private theorem hType_mono (structs : List (String × List Ty)) :
    ∀ {F₁ F₂ : Nat}, F₁ ≤ F₂ → ∀ ty, Ty.hType structs F₁ ty = true → Ty.hType structs F₂ ty = true
  | 0, F₂, _, ty, h => by
    cases F₂ with
    | zero => exact h
    | succ _ => cases ty <;> first | exact h | simp [Ty.hType] at h
  | F₁ + 1, F₂, hle, ty, h => by
    obtain ⟨F₂', rfl⟩ : ∃ F₂', F₂ = F₂' + 1 := ⟨F₂ - 1, by omega⟩
    cases ty with
    | int _ | ptr _ | objRef _ | unit | enum _ | constRef _ => exact h
    | array e len =>
      simp only [Ty.hType] at h ⊢
      exact hType_mono structs (by omega) e h
    | struct name =>
      simp only [Ty.hType] at h ⊢
      cases hs : structs.lookup name with
      | none => simp [hs] at h
      | some fs =>
        simp only [hs, List.all_eq_true] at h ⊢
        exact fun t ht => hType_mono structs (by omega) t (h t ht)

private theorem foldl_set_shift (o : Nat) :
    ∀ (cs : List H.MByte) (k : Nat) (a : Array H.MByte),
      (cs.zipIdx k).foldl (fun a (c, i) => a.set! (o + i) c) a =
      (cs.zipIdx 0).foldl (fun a (c, i) => a.set! (o + k + i) c) a
  | [], _, _ => rfl
  | c :: cs, k, a => by
    simp only [List.zipIdx_cons, List.foldl_cons, Nat.add_zero]
    rw [foldl_set_shift o cs (k + 1), foldl_set_shift (o + k) cs 1]
    simp only [Nat.add_assoc]

private theorem state_write_nil (st : H.State) (b o : Nat) :
    st.write (.at b o) [] = st := by
  cases st with
  | mk w bs hq =>
    simp only [H.State.write, List.zipIdx_nil, List.foldl_nil]
    congr 1
    apply Array.ext
    · simp
    · intro i hi1 hi2
      by_cases hbi : b = i
      · subst hbi
        simp only [Array.getElem_modify_self]
      · simp [Array.getElem_modify_of_ne, hbi]

private theorem state_write_append (st : H.State) (b o : Nat) (cs₁ cs₂ : List H.MByte) :
    (st.write (.at b o) cs₁).write (.at b (o + cs₁.length)) cs₂ = st.write (.at b o) (cs₁ ++ cs₂) := by
  have hblk_eq : ∀ blk : H.MemBlock,
      { blk with bytes := ((cs₂.zipIdx 0).foldl (fun a (c, i) => a.set! (o + cs₁.length + i) c)
          ((cs₁.zipIdx 0).foldl (fun a (c, i) => a.set! (o + i) c) blk.bytes)) } =
      { blk with bytes := (((cs₁ ++ cs₂).zipIdx 0).foldl (fun a (c, i) => a.set! (o + i) c) blk.bytes) } := fun blk => by
    congr 1
    rw [List.zipIdx_append, List.foldl_append, Nat.zero_add]
    exact (foldl_set_shift o cs₂ cs₁.length _).symm
  cases st with
  | mk w bs hq =>
    simp only [H.State.write]
    congr 1
    apply Array.ext
    · simp
    · intro i hi1 hi2
      by_cases hbi : b = i
      · subst hbi
        simp only [Array.getElem_modify_self]
        exact hblk_eq _
      · simp [Array.getElem_modify_of_ne, hbi]

private theorem foldlM_sizeOf_replicate (structs : List (String × List Ty)) (fuel : Nat) (elem : Ty) (sz : Nat)
    (hsz : H.sizeOf structs fuel elem = some sz) :
    ∀ (k acc : Nat),
      (List.replicate k elem).foldlM (fun a t => (a + ·) <$> H.sizeOf structs fuel t) acc = some (acc + k * sz)
  | 0, acc => by simp
  | k + 1, acc => by
    simp only [List.replicate_succ, List.foldlM_cons, hsz, Option.bind_eq_bind, Option.map_eq_map,
      Option.map_some, Option.bind_some]
    have ih := foldlM_sizeOf_replicate structs fuel elem sz hsz k (acc + sz)
    simp only [Option.map_eq_map] at ih
    rw [ih]
    congr 1
    rw [Nat.succ_mul]
    omega

/-- `gepOffset` of `.ptr T` at `[0, idx]` equals the sum of sizes of the first `idx` fields of `T`. -/
private theorem gepOffset_field {structs : List (String × List Ty)} {w : H.Val → Nat}
    (hw : ∀ b k, w (.int b k) = k) {T : Ty} {fts : List Ty} {szT idx δ : Nat} {ft : Ty}
    (hfts : T.fieldTys structs = some fts)
    (hszT : H.sizeOf structs H.sizeFuel T = some szT) (hidx : fts[idx]? = some ft)
    (hδ : (fts.take idx).foldlM (fun a t => (a + ·) <$> H.sizeOf structs H.sizeFuel t) 0 = some δ) :
    H.gepOffset structs w (.ptr T) [.int 256 0, .int 256 idx] = some δ := by
  obtain ⟨F, hfuel⟩ : ∃ F, H.sizeFuel = F + 1 := ⟨H.sizeFuel - 1, by decide⟩
  cases T with
  | struct name =>
    simp only [Ty.fieldTys] at hfts
    simp only [H.gepOffset, hszT, hfts, hw, hidx, hδ, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  | array elem len =>
    simp only [Ty.fieldTys, Option.some.injEq] at hfts
    subst hfts
    have hlt : idx < len := by
      have := List.getElem?_eq_some_iff.mp hidx
      simpa using this.1
    rw [hfuel] at hszT
    simp only [H.sizeOf, Option.map_eq_some_iff] at hszT
    obtain ⟨sz, hsz, rfl⟩ := hszT
    have hsz' := H.sizeOf_mono structs F elem sz H.sizeFuel (by omega) hsz
    have htake : (List.replicate len elem).take idx = List.replicate idx elem := by
      simp [List.take_replicate, Nat.min_eq_left (Nat.le_of_lt hlt)]
    rw [htake, foldlM_sizeOf_replicate structs H.sizeFuel elem sz hsz' idx 0, Nat.zero_add, Option.some.injEq] at hδ
    subst hδ
    have hszT' : H.sizeOf structs H.sizeFuel (.array elem len) = some (len * sz) := by
      rw [hfuel]; simp [H.sizeOf, hsz]
    simp only [H.gepOffset, hszT', hsz', Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, hw, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  | _ => simp [Ty.fieldTys] at hfts

/-! ## Simulation of `splitOk` (`splitSim`) -/

private theorem not_mem_ids_of_idSet_none {f : HFunc} {p : Nat} (h : f.idSet.find? p = none) : p ∉ f.ids := by
  intro hmem
  have h1 : f.idSet.find? p = (f.ids.map (·, ())).lookup p := Steps.NatMap.find?_ofList _ p
  rw [h] at h1
  have h2 : ∀ l : List Nat, p ∈ l → (l.map (·, ())).lookup p = some () := by
    intro l
    induction l with
    | nil => intro hm; cases hm
    | cons y ys ih =>
      intro hm
      simp only [List.map_cons, List.lookup_cons]
      by_cases hy : p = y
      · subst hy; simp
      · have hne : (p == y) = false := beq_false_of_ne hy
        rw [hne]
        exact ih (List.mem_cons.mp hm |>.resolve_left hy)
  rw [h2 f.ids hmem] at h1
  cases h1

private theorem splitFields_step {fids : Steps.NatMap Unit} {T : Ty} {ptr : Operand} {idx : Nat}
    {v : Operand} {args : List AggArg} {ft : Ty} {fts : List Ty} {out rest : List HStmt}
    (hsf : splitFieldsOk fids T ptr idx (.op v :: args) (ft :: fts) out = some rest) :
    ∃ p rest2, out = ⟨[(p, .objRef ft)], .objProj T ptr [.imm 256 idx]⟩ :: ⟨[], .objStore ft (.var p) v⟩ :: rest2 ∧
      fids.find? p = none ∧ splitFieldsOk fids T ptr (idx + 1) args fts rest2 = some rest := by
  cases out with
  | nil => simp [splitFieldsOk] at hsf
  | cons s1 out1 =>
    cases out1 with
    | nil => simp [splitFieldsOk] at hsf
    | cons s2 rest2 =>
      rcases s1 with ⟨ds1, i1⟩
      rcases s2 with ⟨ds2, i2⟩
      simp only [splitFieldsOk] at hsf
      split at hsf
      · rename_i p tyP T' ptr' idx' ft' p' v'
        split at hsf
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
          obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hfr⟩, rfl⟩, rfl⟩, rfl⟩ := hc
          exact ⟨p', rest2, rfl, hfr, hsf⟩
        · cases hsf
      · cases hsf

/-- Execute the `2 * fts.length` per-field `obj.proj` + `obj.store` statements of `splitFieldsOk` when the
    whole-aggregate pointer `.ptr blk o` is in bounds for `szT`. -/
private theorem splitFields_exec {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : HFunc}
    {T : Ty} {ptr : Operand} {fts0 : List Ty} {szT blk o : Nat}
    (hfts0 : T.fieldTys c.structs = some fts0)
    (hszT : H.sizeOf c.structs H.sizeFuel T = some szT) (hptr_ids : ∀ x ∈ ptr.ids, x ∈ f.ids)
    {e : HEnv} (hpe : H.evalOp e ptr = some (.ptr blk o))
    {mblk : H.MemBlock}
    (hbound : o + szT ≤ mblk.size) (hwrap : o + szT < 2 ^ 256) :
    ∀ (idx δ : Nat) (args : List AggArg) (fts : List Ty) (vs : List H.Val) (out rest : List HStmt)
      (e_s : HEnv) (st : H.State) (bo : (HLang c I).BO),
      fts0.drop idx = fts →
      (fts0.take idx).foldlM (fun a t => (a + ·) <$> H.sizeOf c.structs H.sizeFuel t) 0 = some δ →
      (∀ t ∈ fts, Ty.hType c.structs H.sizeFuel t = true) →
      (∀ a ∈ args, ∀ v, a = .op v → ∀ x ∈ v.ids, x ∈ f.ids) →
      args.mapM (H.evalAggArg c e) = some vs →
      H.Val.fitsEach c.structs vs fts = true →
      splitFieldsOk f.idSet T ptr idx args fts out = some rest →
      Ext f e_s e →
      (∃ mblk', st.blocks[blk]? = some mblk' ∧ mblk'.size = mblk.size) →
      δ + (H.Val.cellsAll vs).length ≤ szT →
      ExecBodyO (HLang c I) C e_s out st bo →
      ∃ e_s', Ext f e_s' e ∧
        ExecBodyO (HLang c I) C e_s' rest (st.write (.at blk (o + δ)) (H.Val.cellsAll vs)) bo := by
  intro idx δ args
  induction args generalizing idx δ with
  | nil =>
    intro fts vs out rest e_s st bo _ _ _ _ hmap _ hsf hext _ _ hex
    cases fts with
    | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmap
      subst hmap
      simp only [splitFieldsOk, Option.some.injEq] at hsf
      subst hsf
      exact ⟨e_s, hext, by simpa [H.Val.cellsAll, state_write_nil] using hex⟩
    | cons _ _ => simp [splitFieldsOk] at hsf
  | cons arg args ih =>
    intro fts vs out rest e_s st bo hdrop hδ hht hids hmap hfit hsf hext hst_blk hlen hex
    cases arg with
    | zero _ => cases fts <;> simp [splitFieldsOk] at hsf
    | op v =>
      cases fts with
      | nil => simp [splitFieldsOk] at hsf
      | cons ft fts' =>
        obtain ⟨p, rest2, rfl, hfresh, hsf'⟩ := splitFields_step hsf
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at hmap
        obtain ⟨val, hval, vs', hmap', rfl⟩ := hmap
        simp only [H.Val.fitsEach, Bool.and_eq_true] at hfit
        obtain ⟨hfit1, hfit'⟩ := hfit
        have hidx_eq : fts0[idx]? = some ft := by
          have := congrArg (·[0]?) hdrop
          simpa [List.getElem?_drop] using this
        have hft_ht : Ty.hType c.structs H.sizeFuel ft = true := hht ft (List.mem_cons_self ..)
        obtain ⟨sz, hsz⟩ := Ty.hType_sizeOf c.structs H.sizeFuel ft hft_ht
        have hval_len : val.cells.length = sz := cells_len (le_refl _) hft_ht hsz hfit1
        have hcells_len : (H.Val.cellsAll (val :: vs')).length = sz + (H.Val.cellsAll vs').length := by
          simp [H.Val.cellsAll, hval_len]
        -- Step 1: `obj.proj T ptr [idx]`
        have hgep : H.gepOffset c.structs st.word (.ptr T) [.int 256 0, .int 256 idx] = some δ :=
          gepOffset_field (fun _ _ => rfl) hfts0 hszT hidx_eq hδ
        have hptr_s : H.evalOp e_s ptr = some (.ptr blk o) := (evalOp_ext hext hptr_ids).trans hpe
        have hs1_inst : H.stepInst c I e_s st (.objProj T ptr [.imm 256 idx]) = .ok [.ptr blk (o + δ)] st := by
          dsimp only [H.stepInst]
          rw [hptr_s]
          simp only [List.mapM_cons, List.mapM_nil, H.evalOp, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, H.Val.isScalar, List.all_cons, List.all_nil, Bool.and_self, ite_true, hgep]
          have hlt : o + δ < 2 ^ 256 := by omega
          rw [Nat.mod_eq_of_lt hlt]
        have hstep1_det : ∀ R, HStep c I e_s st ⟨[(p, .objRef ft)], .objProj T ptr [.imm 256 idx]⟩ R →
            R = .ok [.ptr blk (o + δ)] st := by
          intro R hr
          cases hr with
          | ok h => obtain ⟨rfl, rfl⟩ := H.IRes.ok.inj (h.symm.trans hs1_inst); rfl
          | ub h => rw [hs1_inst] at h; cases h
          | exit h => rw [hs1_inst] at h; cases h
          | alloca h => cases h
          | objAlloc h => cases h
          | malloc h => cases h
          | exhausted h => cases h
        match hex with
        | .call hcs _ _ _ _ => simp [Cfg.hSyn_call] at hcs
        | .callHalt hcs _ _ => simp [Cfg.hSyn_call] at hcs
        | .halt hst1 => cases hstep1_det _ hst1
        | .step (env' := e_s1) hst1 hbv1 hex2 =>
          cases hstep1_det _ hst1
          have hp_not : p ∉ f.ids := not_mem_ids_of_idSet_none hfresh
          have hext1 : Ext f e_s1 e := bindVals_fresh hext (fun d hd => by rw [List.mem_singleton.mp hd]; exact hp_not) hbv1
          have hep : e_s1[p]? = some (H.Val.ptr blk (o + δ)) := LsCover.bindVals_one hbv1
          -- Step 2: `obj.store ft (.var p) v`
          have hv_s : H.evalOp e_s1 v = some val := by
            have hv_e : H.evalOp e v = some val := by simpa [H.evalAggArg] using hval
            exact (evalOp_ext hext1 (hids (.op v) (List.mem_cons_self ..) v rfl)).trans hv_e
          obtain ⟨mblk', hmblk', hmsz⟩ := hst_blk
          have hrange : st.range (.ptr blk (o + δ)) sz = some (if sz = 0 then .empty else .at blk (o + δ)) := by
            simp only [H.State.range]
            split
            · rfl
            · simp only [hmblk', hmsz]
              rw [ite_eq_left (by omega)]
          have hs2_inst : H.stepInst c I e_s1 st (.objStore ft (.var p) v) =
              .ok [] (st.write (.at blk (o + δ)) val.cells) := by
            dsimp only [H.stepInst]
            rw [show H.evalOp e_s1 (.var p) = some (H.Val.ptr blk (o + δ)) from hep]
            simp only [H.Val.isScalar, ite_true, hv_s, hft_ht, hfit1, Bool.and_self, hsz, hrange]
            split
            · rename_i hsz0
              have hcnil : val.cells = [] := List.eq_nil_of_length_eq_zero (by rw [hval_len]; exact hsz0)
              rw [hcnil, state_write_nil]
              rfl
            · rfl
          have hstep2_det : ∀ R, HStep c I e_s1 st ⟨[], .objStore ft (.var p) v⟩ R →
              R = .ok [] (st.write (.at blk (o + δ)) val.cells) := by
            intro R hr
            cases hr with
            | ok h => obtain ⟨rfl, rfl⟩ := H.IRes.ok.inj (h.symm.trans hs2_inst); rfl
            | ub h => rw [hs2_inst] at h; cases h
            | exit h => rw [hs2_inst] at h; cases h
            | alloca h => cases h
            | objAlloc h => cases h
            | malloc h => cases h
            | exhausted h => cases h
          match hex2 with
          | .call hcs _ _ _ _ => simp [Cfg.hSyn_call] at hcs
          | .callHalt hcs _ _ => simp [Cfg.hSyn_call] at hcs
          | .halt hst2 => cases hstep2_det _ hst2
          | .step (env' := e_s2) hst2 hbv2 hex3 =>
            cases hstep2_det _ hst2
            have hbv2_eq : e_s1 = e_s2 := by simpa [HLang, H.bindVals, hSyn] using hbv2
            subst hbv2_eq
            have hdrop' : fts0.drop (idx + 1) = fts' := by
              rw [← List.drop_drop, hdrop]; rfl
            have hδ' : (fts0.take (idx + 1)).foldlM (fun a t => (a + ·) <$> H.sizeOf c.structs H.sizeFuel t) 0 =
                some (δ + sz) := by
              rw [List.take_add_one, hidx_eq, List.foldlM_append]
              simp only [Option.bind_eq_bind, Option.map_eq_map] at hδ ⊢
              simp [hδ, hsz]
            have hst_blk' : ∃ mblk'', (st.write (.at blk (o + δ)) val.cells).blocks[blk]? = some mblk'' ∧
                mblk''.size = mblk.size := by
              have hlt_blk : blk < st.blocks.size := (Array.getElem?_eq_some_iff.mp hmblk').1
              have hget : st.blocks[blk] = mblk' := (Array.getElem?_eq_some_iff.mp hmblk').2
              refine ⟨{ mblk' with bytes := val.cells.zipIdx.foldl (fun a (c, i) => a.set! (o + δ + i) c) mblk'.bytes }, ?_, hmsz⟩
              simp only [H.State.write, Array.getElem?_eq_getElem (show blk < (st.blocks.modify blk _).size by simpa using hlt_blk), Array.getElem_modify_self, hget]
            obtain ⟨e_s', hext', hex'⟩ := ih (idx + 1) (δ + sz) fts' vs' rest2 rest e_s1
              (st.write (.at blk (o + δ)) val.cells) bo hdrop' hδ'
              (fun t ht => hht t (List.mem_cons_of_mem _ ht))
              (fun a ha => hids a (List.mem_cons_of_mem _ ha))
              hmap' hfit' hsf' hext1 hst_blk' (by omega) hex3
            refine ⟨e_s', hext', ?_⟩
            rw [H.Val.cellsAll, ← state_write_append, hval_len, Nat.add_assoc]
            exact hex'

private theorem splitFields_first_proj {fids : Steps.NatMap Unit} {T : Ty} {ptr : Operand}
    {args : List AggArg} {fts : List Ty} {out rest : List HStmt}
    (hne : fts ≠ []) (hsf : splitFieldsOk fids T ptr 0 args fts out = some rest) :
    ∃ p ft rest1, out = ⟨[(p, .objRef ft)], .objProj T ptr [.imm 256 0]⟩ :: rest1 := by
  cases fts with
  | nil => exact (hne rfl).elim
  | cons ft fts' =>
    cases args with
    | nil => simp [splitFieldsOk] at hsf
    | cons a args' =>
      cases a with
      | zero _ => simp [splitFieldsOk] at hsf
      | op v =>
        obtain ⟨p, rest2, hout, -, -⟩ := splitFields_step hsf
        exact ⟨p, ft, ⟨[], .objStore ft (.var p) v⟩ :: rest2, hout⟩

private theorem body_split {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : HFunc}
    (hP : hPre f = true) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (inp out : List HStmt) (k : Nat),
      blk.body.drop k = inp →
      splitBodyOk c.structs f.defMap f.idSet inp out = true →
      ∀ {e_s e : HEnv} {st : H.State} {bo : (HLang c I).BO},
      Ext f e_s e → DefPoint (makeFitSpec c) f b k e st →
      ExecBodyO (HLang c I) C e_s out st bo →
      (∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBodyO (HLang c I) C e inp st (.halt x)) ∨
      (∃ x, bo = .halt x ∧ ExecBodyO (HLang c I) C e inp st (.halt x)) ∨
      ∃ e_s' e' st', bo = .cont e_s' st' ∧ ExecBodyO (HLang c I) C e inp st (.cont e' st') ∧
        Ext f e_s' e' ∧ DefPoint (makeFitSpec c) f b blk.body.length e' st'
  | [], out, k, hk, hok, e_s, e, st, bo, hext, hD, hex => by
    simp only [splitBodyOk, List.isEmpty_iff] at hok
    subst hok
    match hex with
    | .nil =>
    have hge : blk.body.length ≤ k := List.drop_eq_nil_iff.mp hk
    have hD' : DefPoint (makeFitSpec c) f b blk.body.length e st := by
      intro ba ka blka sa hba hsa hsupp t ht hdom
      exact hD ba ka blka sa hba hsa hsupp t ht (by
        rcases hdom with hp | ⟨blk', hblk', hphi | ⟨j, hj, s', hs', hv⟩⟩ | hanc
        · exact .inl hp
        · exact .inr (.inl ⟨blk', hblk', .inl hphi⟩)
        · have : blk' = blk.skel := Option.some.inj (hblk'.symm.trans (by rw [DefinedH.skel_block?, hb]; rfl))
          subst this
          exact .inr (.inl ⟨blk.skel, hblk', .inr ⟨j, Nat.lt_of_lt_of_le hj (by simpa [HBlock.skel] using hge), s', hs', hv⟩⟩)
        · exact .inr (.inr hanc))
    exact .inr (.inr ⟨e_s, e, st, rfl, .nil, hext, hD'⟩)
  | s :: ss, out, k, hk, hok, e_s, e, st, bo, hext, hD, hex => by
    have hs : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hk
      simpa [List.getElem?_drop] using this
    have hs_mem : s ∈ blk.body := List.mem_of_getElem? hs
    have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
    have hin := HFunc.blockIn hbm
    have hk' : blk.body.drop (k + 1) = ss := by
      have := congrArg (List.drop 1) hk
      rw [List.drop_drop] at this
      simpa [Nat.add_comm] using this
    simp only [splitBodyOk] at hok
    split at hok
    · rename_i hhd
      obtain ⟨ts, rfl⟩ : ∃ ts, out = s :: ts := by
        cases out with
        | nil => simp at hhd
        | cons t ts =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          exact ⟨ts, by rw [hhd]⟩
      simp only [List.tail_cons] at hok
      have harg_ids : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∈ f.ids := hin.ops s hs_mem
      match hex with
      | .step hst hbv hrest =>
        have hst' := hstep_ext hext harg_ids hst
        obtain ⟨e₁, hbv', hext'⟩ := bindVals_ext hext hbv
        have hD' := DefFacts.defPoint_succ (st := st) hP hb hr hs hD hbv'
          (fun hsupp => (makeFitSpec c).run hsupp trivial hst')
        rcases body_split hP hb hr ss ts (k + 1) hk' hok hext' (makeFit_stab hD') hrest with
          ⟨x, hx, h'⟩ | ⟨x, rfl, h'⟩ | ⟨e_s', e', st', rfl, h', hext'', hD''⟩
        · exact .inl ⟨x, hx, .step hst' hbv' h'⟩
        · exact .inr (.inl ⟨x, rfl, .step hst' hbv' h'⟩)
        · exact .inr (.inr ⟨e_s', e', st', rfl, .step hst' hbv' h', hext'', hD''⟩)
      | .halt hst =>
        have hst' := hstep_ext hext harg_ids hst
        exact .inr (.inl ⟨_, rfl, .halt hst'⟩)
      | .call (as := as) (vs := vs) hcs ha hc hbv hrest =>
        have hcall := Cfg.hSyn_call.mp hcs
        have ha' : as.mapM (H.evalOp e) = some vs := by
          have hids_as : ∀ o ∈ as, ∀ x ∈ o.ids, x ∈ f.ids := fun o ho x hx =>
            harg_ids o (by rw [hcall]; simp [HInst.ops, Inst.args, ho]) x hx
          exact (AddFresh.mapM_evalOp_ext hext hids_as).symm.trans ha
        obtain ⟨e₁, hbv', hext'⟩ := bindVals_ext hext hbv
        have hD' := DefFacts.defPoint_succ hP hb hr hs hD hbv' (fun hsupp => by
          obtain ⟨_, _, _, _, -, hi⟩ := makeSupp_inv hsupp
          rw [hcall] at hi; cases hi)
        rcases body_split hP hb hr ss ts (k + 1) hk' hok hext' (makeFit_stab hD') hrest with
          ⟨x, hx, h'⟩ | ⟨x, rfl, h'⟩ | ⟨e_s', e', st', rfl, h', hext'', hD''⟩
        · exact .inl ⟨x, hx, .call hcs ha' hc hbv' h'⟩
        · exact .inr (.inl ⟨x, rfl, .call hcs ha' hc hbv' h'⟩)
        · exact .inr (.inr ⟨e_s', e', st', rfl, .call hcs ha' hc hbv' h', hext'', hD''⟩)
      | .callHalt (as := as) (vs := vs) hcs ha hc =>
        have hcall := Cfg.hSyn_call.mp hcs
        have ha' : as.mapM (H.evalOp e) = some vs := by
          have hids_as : ∀ o ∈ as, ∀ x ∈ o.ids, x ∈ f.ids := fun o ho x hx =>
            harg_ids o (by rw [hcall]; simp [HInst.ops, Inst.args, ho]) x hx
          exact (AddFresh.mapM_evalOp_ext hext hids_as).symm.trans ha
        exact .inr (.inl ⟨_, rfl, .callHalt hcs ha' hc⟩)
    · -- Split aggregate `obj.store T ptr (.var m)`
      cases hsd : s.dsts with
      | cons _ _ => simp [hsd] at hok
      | nil =>
        cases hsi : s.inst with
        | objStore T ptr mOp =>
          cases mOp with
          | imm _ _ => simp [hsd, hsi] at hok
          | var m =>
            simp only [hsd, hsi] at hok
            split at hok
            · rename_i hTcond
              simp only [Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true, decide_eq_true_eq] at hTcond
              obtain ⟨⟨hT, hnv⟩, szT, hszT, hsz_pos⟩ := hTcond
              cases hfts : T.fieldTys c.structs with
              | none => simp [hfts] at hok
              | some fts =>
                rw [defMap_defStmt_eq] at hok
                cases hdm : defStmt f m with
                | none => simp [hfts, hdm] at hok
                | some sm =>
                  simp only [hfts, hdm] at hok
                  split at hok
                  · rename_i hne_fts
                    have hfts_ne : fts ≠ [] := by simpa [List.isEmpty_iff] using hne_fts
                    rcases hsmd : sm.dsts with _ | ⟨⟨d, tym⟩, _ | ⟨_, _⟩⟩
                    · simp [hsmd] at hok
                    · cases hsmi : sm.inst with
                      | aggMake T' args =>
                        simp only [hsmd, hsmi] at hok
                        split at hok
                        · rename_i hmc
                          simp only [Bool.and_eq_true, beq_iff_eq] at hmc
                          obtain ⟨⟨hdm_eq, hT_eq⟩, hlen_eq⟩ := hmc
                          rcases hdm_eq.symm with rfl; rcases hT_eq.symm with rfl
                          cases hsf : splitFieldsOk f.idSet T ptr 0 args fts out with
                          | none => simp [hsf] at hok
                          | some rest =>
                            simp only [hsf] at hok
                            obtain ⟨bm, km, blkm, hbm', hsm, hdm_mem⟩ := defStmt_pos hP hdm
                            have hsupp_m : (makeFitSpec c).supp sm = true := by simp [makeFitSpec, makeSupp, hsmd, hsmi]
                            have hmdom : DomAt f.skel f.dom b k m :=
                              ops_dom hP hb hr hs (.var m) (by rw [hsi]; simp [HInst.ops]) m rfl
                            obtain ⟨-, u, hu, hval_m⟩ := hD bm km blkm sm hbm' hsm hsupp_m m hdm_mem hmdom
                            simp only [makeFitSpec, hsmi, Option.bind_eq_some_iff] at hval_m
                            obtain ⟨vs, hmap_vs, hfit_ite⟩ := hval_m
                            split at hfit_ite
                            · rename_i hfit_agg
                              simp only [Option.some.injEq] at hfit_ite
                              subst hfit_ite
                              have hptr_ids : ∀ x ∈ ptr.ids, x ∈ f.ids :=
                                hin.ops s hs_mem ptr (by rw [hsi]; simp [HInst.ops])
                              have hinm := HFunc.blockIn (List.mem_of_find?_eq_some hbm')
                              have hsm_mem : sm ∈ blkm.body := List.mem_of_getElem? hsm
                              have hargs_ids : ∀ a ∈ args, ∀ v, a = .op v → ∀ x ∈ v.ids, x ∈ f.ids := fun a ha v hav x hx =>
                                hinm.ops sm hsm_mem v (by rw [hsmi]; simp [HInst.ops, List.mem_filterMap]; exact ⟨a, ha, by simp [hav, AggArg.operand?]⟩) x hx
                              obtain ⟨p0, ft0, rest1, hout_eq⟩ := splitFields_first_proj hfts_ne hsf
                              have hptr_scalar : ∃ x, H.evalOp e ptr = some x ∧ x.isScalar = true := by
                                have hptr_e : H.evalOp e_s ptr = H.evalOp e ptr := evalOp_ext hext hptr_ids
                                cases hpe_s : H.evalOp e_s ptr with
                                | none =>
                                  have hex' : ExecBodyO (HLang c I) C e_s (⟨[(p0, .objRef ft0)], .objProj T ptr [.imm 256 0]⟩ :: rest1) st bo :=
                                    hout_eq ▸ hex
                                  match hex' with
                                  | .call hcs _ _ _ _ => simp [Cfg.hSyn_call] at hcs
                                  | .callHalt hcs _ _ => simp [Cfg.hSyn_call] at hcs
                                  | .step hst1 _ _ =>
                                    cases hst1 with
                                    | ok h => dsimp only [H.stepInst] at h; rw [hpe_s] at h; simp at h
                                    | alloca h => cases h
                                    | objAlloc h => cases h
                                    | malloc h => cases h
                                  | .halt hst1 =>
                                    cases hst1 with
                                    | ub h => dsimp only [H.stepInst] at h; rw [hpe_s] at h; simp at h
                                    | exit h => dsimp only [H.stepInst] at h; rw [hpe_s] at h; simp at h
                                    | exhausted h => cases h
                                | some x =>
                                  cases hxs : x.isScalar with
                                  | false =>
                                    have hex' : ExecBodyO (HLang c I) C e_s (⟨[(p0, .objRef ft0)], .objProj T ptr [.imm 256 0]⟩ :: rest1) st bo :=
                                      hout_eq ▸ hex
                                    match hex' with
                                    | .call hcs _ _ _ _ => simp [Cfg.hSyn_call] at hcs
                                    | .callHalt hcs _ _ => simp [Cfg.hSyn_call] at hcs
                                    | .step hst1 _ _ =>
                                      cases hst1 with
                                      | ok h => dsimp only [H.stepInst] at h; rw [hpe_s] at h; simp_all [List.mapM_cons, List.mapM_nil, H.evalOp]
                                      | alloca h => cases h
                                      | objAlloc h => cases h
                                      | malloc h => cases h
                                    | .halt hst1 =>
                                      cases hst1 with
                                      | ub h => dsimp only [H.stepInst] at h; rw [hpe_s] at h; simp_all [List.mapM_cons, List.mapM_nil, H.evalOp]
                                      | exit h => dsimp only [H.stepInst] at h; rw [hpe_s] at h; simp_all [List.mapM_cons, List.mapM_nil, H.evalOp]
                                      | exhausted h => cases h
                                  | true => exact ⟨x, hptr_e.symm.trans hpe_s, hxs⟩
                              obtain ⟨x, hpe, hxsc⟩ := hptr_scalar
                              cases hrng : st.range x szT with
                              | none =>
                                have hub : HStep c I e st s (.halt .ub) := .ub (by
                                  rw [hsi]; dsimp only [H.stepInst]; rw [hpe]; simp only [hxsc, ite_true, H.evalOp, hu, hT, hfit_agg, Bool.and_self, hszT, hrng])
                                exact .inl ⟨.ub, .inl rfl, .halt hub⟩
                              | some r =>
                                have hne0 : szT ≠ 0 := by omega
                                cases x with
                                | ptr blk_id o =>
                                  have hrng' := hrng
                                  simp only [H.State.range, hne0, ite_false] at hrng'
                                  cases hblk : st.blocks[blk_id]? with
                                  | none => simp [hblk] at hrng'
                                  | some mblk =>
                                    simp only [hblk] at hrng'
                                    split at hrng'
                                    · rename_i hbounds
                                      simp only [Option.some.injEq] at hrng'
                                      subst hrng'
                                      obtain ⟨fs', hfs_eq, hfitEach⟩ := agg_of_fitsIn hfit_agg hfts
                                      obtain rfl : vs = fs' := by cases hfs_eq; rfl
                                      obtain ⟨F, hfuel⟩ : ∃ F, H.sizeFuel = F + 1 := ⟨H.sizeFuel - 1, by decide⟩
                                      have hfts_ht : ∀ ft ∈ fts, Ty.hType c.structs H.sizeFuel ft = true := fun ft hft =>
                                        hType_mono c.structs (F₁ := F) (F₂ := H.sizeFuel) (by omega) ft (hType_fieldTys (by rwa [← hfuel]) hfts ft hft)
                                      have hall_len : (H.Val.cellsAll vs).length = szT := by
                                        have := cells_len (le_refl _) hT hszT hfit_agg
                                        simpa [H.Val.cells] using this
                                      obtain ⟨e_s', hext', hex_rest⟩ := splitFields_exec hfts hszT hptr_ids
                                        hpe hbounds.1 hbounds.2
                                        0 0 args fts vs out rest e_s st bo
                                        (by simp) (by simp) hfts_ht hargs_ids hmap_vs hfitEach hsf hext
                                        ⟨mblk, hblk, rfl⟩ (by rw [Nat.zero_add, hall_len]) hex
                                      have hs_step : HStep c I e st s (.ok [] (st.write (.at blk_id o) (H.Val.agg vs).cells)) :=
                                        .ok (by
                                          rw [hsi]; dsimp only [H.stepInst]; rw [hpe]; simp only [hxsc, ite_true, H.evalOp, hu, hT, hfit_agg, Bool.and_self, hszT, hrng])
                                      have hbv_s : H.bindVals c.structs e s.dsts [] = some e := by simp [hsd, H.bindVals]
                                      have hD' := DefFacts.defPoint_succ (st := st) hP hb hr hs hD hbv_s
                                        (fun hsupp => by
                                          obtain ⟨_, _, _, _, -, hi⟩ := makeSupp_inv hsupp
                                          rw [hsi] at hi; cases hi)
                                      simp only [Nat.add_zero] at hex_rest
                                      rcases body_split hP hb hr ss rest (k + 1) hk' hok hext' (makeFit_stab hD') hex_rest with
                                        ⟨x, hx, h'⟩ | ⟨x, rfl, h'⟩ | ⟨e_s'', e'', st'', rfl, h', hext'', hD''⟩
                                      · exact .inl ⟨x, hx, .step hs_step hbv_s h'⟩
                                      · exact .inr (.inl ⟨x, rfl, .step hs_step hbv_s h'⟩)
                                      · exact .inr (.inr ⟨e_s'', e'', st'', rfl, .step hs_step hbv_s h', hext'', hD''⟩)
                                    · simp at hrng'
                                | int _ _ | agg _ | cref _ _ _ => simp [H.State.range, hne0] at hrng
                            · cases hfit_ite
                        · simp at hok
                      | _ => simp [hsmd, hsmi] at hok
                    · simp [hsmd] at hok
                  · simp at hok
            · simp at hok
        | _ => simp [hsd, hsi] at hok

/-- Soundness of `splitOk`: `f_s` refines `f` at `Rel.eqSub`. -/
theorem splitSim {c : H.Ctx} {I : ExecutionEnv} {f f_s : HFunc} (h : splitOk c.structs f f_s = true) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f_s f := by
  unfold splitOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hP, hname⟩, hparams⟩, hrets⟩, hlen⟩, hblks⟩ := h
  have hF2 : List.Forall₂ (fun b bs : HBlock =>
      bs.id = b.id ∧ bs.phis = b.phis ∧ bs.term = b.term ∧
      splitBodyOk c.structs f.defMap f.idSet b.body bs.body = true) f.blocks f_s.blocks := by
    refine List.forall₂_iff_zip.mpr ⟨hlen.symm, fun {a b} hp => ?_⟩
    have hpk := hblks (a, b) hp
    exact ⟨hpk.1.1.1, hpk.1.1.2, hpk.1.2, hpk.2⟩
  have hfind : ∀ {id : Nat} {bs : HBlock}, hSyn.block? f_s id = some bs →
      ∃ b, hSyn.block? f id = some b ∧ bs.id = b.id ∧ bs.phis = b.phis ∧ bs.term = b.term ∧
        splitBodyOk c.structs f.defMap f.idSet b.body bs.body = true := by
    intro id bs hbs
    have go : ∀ {l₁ l₂ : List HBlock},
        List.Forall₂ (fun b bs : HBlock =>
          bs.id = b.id ∧ bs.phis = b.phis ∧ bs.term = b.term ∧
          splitBodyOk c.structs f.defMap f.idSet b.body bs.body = true) l₁ l₂ →
        l₂.find? (·.id == id) = some bs →
        ∃ b, l₁.find? (·.id == id) = some b ∧ bs.id = b.id ∧ bs.phis = b.phis ∧ bs.term = b.term ∧
          splitBodyOk c.structs f.defMap f.idSet b.body bs.body = true := by
      intro l₁ l₂ hf
      induction hf with
      | nil => intro hf'; simp at hf'
      | cons h1 _ ih =>
        intro hf'
        simp only [List.find?_cons, h1.1] at hf' ⊢
        split at hf'
        · cases hf'
          exact ⟨_, rfl, h1⟩
        · exact ih hf'
    exact go hF2 hbs
  have hone : ∀ {C : CallRel (HLang c I)} {e_s e : HEnv} {st : H.State} {prev : Option Nat} {b : Nat}
      {n : Next (HLang c I)},
      Ext f e_s e → BlockInv f c.structs e prev b → DefBlk (makeFitSpec c) f e st prev →
      OneBlock (HLang c I) C f_s (e_s, prev, b, st) n →
      (∃ x, (x = .ub ∨ x = .exhausted) ∧ OneBlock (HLang c I) C f (e, prev, b, st) (.done (.halt x))) ∨
      (∃ o, n = .done o ∧ OneBlock (HLang c I) C f (e, prev, b, st) (.done o)) ∨
      ∃ e_s' e' d st', n = .next (e_s', some b, d, st') ∧
        OneBlock (HLang c I) C f (e, prev, b, st) (.next (e', some b, d, st')) ∧
        Ext f e_s' e' ∧ DefBlk (makeFitSpec c) f e' st' (some b) := by
    intro C e_s e st prev b n hext hbi hDb hblk
    have core : ∀ {bg : HBlock} {e₁' : HEnv} {bo : BOut H.Val H.State H.Outcome},
        hSyn.block? f_s b = some bg → (HLang c I).enter e_s prev bg = some e₁' →
        ExecBodyO (HLang c I) C e₁' bg.body st bo →
        ∃ bf e₁, f.block? b = some bf ∧ bf ∈ f.blocks ∧ bg.term = bf.term ∧
          (HLang c I).enter e prev bf = some e₁ ∧
          ((∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBodyO (HLang c I) C e₁ bf.body st (.halt x)) ∨
           (∃ x, bo = .halt x ∧ ExecBodyO (HLang c I) C e₁ bf.body st (.halt x)) ∨
           ∃ e_s' e' st', bo = .cont e_s' st' ∧ ExecBodyO (HLang c I) C e₁ bf.body st (.cont e' st') ∧
             Ext f e_s' e' ∧ DefPoint (makeFitSpec c) f b bf.body.length e' st') := by
      intro bg e₁' bo hfb_s he₀ hbody
      obtain ⟨bf, hbf, -, hphi, hterm_eq, hbody_ok⟩ := hfind hfb_s
      have hbm : bf ∈ f.blocks := List.mem_of_find?_eq_some hbf
      have hin := HFunc.blockIn hbm
      have hadd_phi : AddFresh.Added (AddFresh.FreshPhi f) bf.phis bg.phis := by
        rw [hphi]; clear hphi
        induction bf.phis with
        | nil => exact .nil
        | cons _ _ ih => exact .keep ih
      rw [← Cfg.enter_eq c I] at he₀
      obtain ⟨e₁, he₁, hext₁⟩ := AddFresh.enter_added hadd_phi hin.phiOps hext he₀
      have hD0 : DefPoint (makeFitSpec c) f b 0 e₁ st :=
        DefFacts.defPoint_zero hP hbf hbi hDb he₁
      exact ⟨bf, e₁, hbf, hbm, hterm_eq, by rw [← Cfg.enter_eq c I]; exact he₁,
        body_split hP hbf hbi.reach bf.body bg.body 0 (by simp) hbody_ok hext₁ hD0 hbody⟩
    cases hblk with
    | @goto _ e₁' e₂' _ _ _ st₂ st₃ bg d hb he₀ hbody ht =>
      obtain ⟨bf, e₁, hbf, hbm, hterm_eq, he₁, hres⟩ := core hb he₀ hbody
      rcases hres with ⟨x, hx, hsrc⟩ | ⟨x, hc, _⟩ | ⟨e_s', e', st', hcont, hsrc, hext', hD'⟩
      · exact .inl ⟨x, hx, .bodyHalt hbf he₁ hsrc⟩
      · cases hc
      · cases hcont
        have hin := HFunc.blockIn hbm
        have ht' : hTRes st₂ (H.stepTerm I e' st₂ bf.term) = some (Cfg.TRes.goto d st₃) := by
          rw [← stepTerm_ext hext' hin.term, ← hterm_eq]; exact ht
        have hst_eq : st₃ = st₂ := by
          unfold hTRes at ht'
          cases hst_t : H.stepTerm I e' st₂ bf.term <;> simp [hst_t] at ht'
          exact ht'.2.symm
        subst hst_eq
        exact .inr (.inr ⟨_, _, d, _, rfl, .goto hbf he₁ hsrc ht', hext', DefFacts.defPoint_edge hbf hD'⟩)
    | @ret _ e₁' e₂' _ _ _ st₂ st₃ bg vs hb he₀ hbody ht =>
      obtain ⟨bf, e₁, hbf, hbm, hterm_eq, he₁, hres⟩ := core hb he₀ hbody
      rcases hres with ⟨x, hx, hsrc⟩ | ⟨x, hc, _⟩ | ⟨e_s', e', st', hcont, hsrc, hext', -⟩
      · exact .inl ⟨x, hx, .bodyHalt hbf he₁ hsrc⟩
      · cases hc
      · cases hcont
        have hin := HFunc.blockIn hbm
        have ht' : hTRes st₂ (H.stepTerm I e' st₂ bf.term) = some (Cfg.TRes.ret vs st₃) := by
          rw [← stepTerm_ext hext' hin.term, ← hterm_eq]; exact ht
        exact .inr (.inl ⟨_, rfl, .ret hbf he₁ hsrc ht'⟩)
    | @halt _ e₁' e₂' _ _ _ st₂ bg x hb he₀ hbody ht =>
      obtain ⟨bf, e₁, hbf, hbm, hterm_eq, he₁, hres⟩ := core hb he₀ hbody
      rcases hres with ⟨x', hx', hsrc⟩ | ⟨x', hc, _⟩ | ⟨e_s', e', st', hcont, hsrc, hext', -⟩
      · exact .inl ⟨x', hx', .bodyHalt hbf he₁ hsrc⟩
      · cases hc
      · cases hcont
        have hin := HFunc.blockIn hbm
        have ht' : hTRes st₂ (H.stepTerm I e' st₂ bf.term) = some (Cfg.TRes.halt x) := by
          rw [← stepTerm_ext hext' hin.term, ← hterm_eq]; exact ht
        exact .inr (.inl ⟨_, rfl, .halt hbf he₁ hsrc ht'⟩)
    | bodyHalt hb he₀ hbody =>
      obtain ⟨bf, e₁, hbf, -, -, he₁, hres⟩ := core hb he₀ hbody
      rcases hres with ⟨x, hx, hsrc⟩ | ⟨x, hx_eq, hsrc⟩ | ⟨_, _, _, hc, _, _, _⟩
      · exact .inl ⟨x, hx, .bodyHalt hbf he₁ hsrc⟩
      · cases hx_eq
        exact .inr (.inl ⟨_, rfl, .bodyHalt hbf he₁ hsrc⟩)
      · cases hc
  have hexec : ∀ {C : CallRel (HLang c I)} {s_s : (HLang c I).BState} {o : (HLang c I).FO},
      ExecBlocksO (HLang c I) C f_s s_s o →
      ∀ {e : HEnv}, Ext f s_s.1 e → BlockInv f c.structs e s_s.2.1 s_s.2.2.1 →
      DefBlk (makeFitSpec c) f e s_s.2.2.2 s_s.2.1 →
      (∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBlocksO (HLang c I) C f (e, s_s.2) (.halt x)) ∨
        ExecBlocksO (HLang c I) C f (e, s_s.2) o := by
    intro C s_s o hrun
    induction hrun with
    | @next s t o' h₁ _ ih =>
      intro e hext hbi hDb
      obtain ⟨e_s, prev, b, st⟩ := s
      rcases hone hext hbi hDb h₁ with
        ⟨x, hx, hsrc⟩ | ⟨_, hc, _⟩ | ⟨e_s', e', d, st', heq, hsrc, hext', hDb'⟩
      · exact .inl ⟨x, hx, .done hsrc⟩
      · cases hc
      · cases heq
        rcases ih hext' (oneBlock_inv (s := (e, prev, b, st)) (t := (e', some b, d, st')) hP hbi hsrc) hDb' with
          ⟨x, hx, h₂⟩ | h₂
        · exact .inl ⟨x, hx, .next hsrc h₂⟩
        · exact .inr (.next hsrc h₂)
    | @done s o' h₁ =>
      intro e hext hbi hDb
      obtain ⟨e_s, prev, b, st⟩ := s
      rcases hone hext hbi hDb h₁ with
        ⟨x, hx, hsrc⟩ | ⟨o₂, heq, hsrc⟩ | ⟨_, _, _, _, hc, _⟩
      · exact .inl ⟨x, hx, .done hsrc⟩
      · cases heq
        exact .inr (.done hsrc)
      · cases hc
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e_blk, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) f_s C C' hC ρ args' args st' st o' ha hs h
  have hhead : ∃ b0, f.blocks.head? = some b0 ∧ e_blk.id = b0.id := by
    have go : ∀ {l₁ l₂ : List HBlock},
        List.Forall₂ (fun b bs : HBlock =>
          bs.id = b.id ∧ bs.phis = b.phis ∧ bs.term = b.term ∧
          splitBodyOk c.structs f.defMap f.idSet b.body bs.body = true) l₁ l₂ →
        l₂.head? = some e_blk → ∃ b0, l₁.head? = some b0 ∧ e_blk.id = b0.id := by
      intro l₁ l₂ hf hh
      cases hf with
      | nil => simp at hh
      | cons h0 _ =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact ⟨_, rfl, h0.1⟩
    exact go hF2 he
  obtain ⟨b0, he₀, hid⟩ := hhead
  have hp' : H.bindVals c.structs {} f.params args = some env := by
    have : H.bindVals c.structs {} f_s.params args = some env := hp
    rwa [hparams] at this
  have hbi0 := entry_inv hP he₀ hp'
  have hDb0 : DefBlk (makeFitSpec c) f env st none := fun _ hp => by cases hp
  have hid' : hSyn.bid e_blk = hSyn.bid b0 := hid
  rw [hid'] at hr
  rcases hexec hr (fun _ _ => rfl) hbi0 hDb0 with ⟨x, hx, hsrc⟩ | hsrc
  · exact ⟨.halt x, ⟨b0, env, he₀, hp', hsrc⟩, .inl ⟨x, rfl, hx⟩⟩
  · exact ⟨og, ⟨b0, env, he₀, hp', hsrc⟩, hog⟩

/-! ## Full checker composing `ObjSplit` + `ObjLs` hops 1-4 + `LsCover` + `LsDead` + `AdceNorm` -/

/-- Check `f_s → f₃` via `ObjLs` hops 1-4 (`AddFresh`, `LsFwd`, `AdceH`, `AggAlias`). -/
def checkHops1to4 (structs : List (String × List Ty)) (globals : List HGlobal) (f_s f' : HFunc) : Bool × HFunc :=
  let S := DomScope.of f_s
  let P := ObjLs.planWith structs f_s f' S
  let dm₁ := P.f₁.defMap
  let Pr := MemAvail.privRootsM structs dm₁ P.f₁
  let ids' := ObjLs.natSet f'.ids
  let L := MemAvail.fwdOfWith structs dm₁ P.f₁ Pr P.X P.R fun y => !ObjLs.inSet ids' y
  let f₂ := LoadStore.stage2With L [] P.f₁
  let folds := ObjLs.foldsOf P f₂
  let f₃ := LoadStore.stage2With folds [] f₂
  let same1 := decide (P.f₁ = f_s)
  let S₁ := if same1 then S else DomScope.of P.f₁
  let ok :=
    hPreWith S.skel S.dom &&
    (same1 || AddFresh.addOkB f_s P.f₁) &&
    (L.isEmpty ||
      (hPreWith S₁.skel S₁.dom &&
        MemAvail.hintOkM structs P.f₁ dm₁ S₁.defs S₁.dom Pr P.R &&
        LoadStore.locatedBM dm₁ S₁.defs S₁.dom L &&
        Cfg.AdceH.checkFuncNoPre structs globals (ImmFold.mapFuncM L P.f₁) f₂)) &&
    (folds.isEmpty || AggAlias.checkFunc structs globals f₂ f₃)
  (ok, f₃)

theorem checkHops1to4_name (structs : List (String × List Ty)) (globals : List HGlobal) (f_s f' : HFunc) :
    (checkHops1to4 structs globals f_s f').2.name = f_s.name := by
  simp only [checkHops1to4, LoadStore.stage2With, LsPlan.dropDefs_name, ImmFold.mapFuncM_eq, ImmFold.mapFunc]
  rfl

theorem checkHops1to4_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f_s f' : HFunc}
    (h : (checkHops1to4 structs globals f_s f').1 = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSimV c I (checkHops1to4 structs globals f_s f').2 f_s := by
  subst hc
  unfold checkHops1to4 at h ⊢
  dsimp only at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hPre0, hA⟩, hFwd⟩, hG⟩ := h
  set P := ObjLs.planWith c.structs f_s f' (DomScope.of f_s)
  set Pr := MemAvail.privRoots c.structs P.f₁
  set L := MemAvail.fwdOf c.structs P.f₁ Pr P.X P.R fun y => !ObjLs.inSet (ObjLs.natSet f'.ids) y
  set f₂ := LoadStore.stage2With L [] P.f₁
  set folds := ObjLs.foldsOf P f₂
  set f₃ := LoadStore.stage2With folds [] f₂
  have h1sim : FuncSimV c I P.f₁ f_s := by
    rcases hA with heq | hA
    · rw [heq]; exact FuncSim.ofEqSub (FuncSim.refl (fundH c I) _)
    · exact FuncSim.ofEqSub (AddFresh.addFresh_sim (AddFresh.addOkB_sound hA))
  have h2sim : FuncSimV c I f₂ P.f₁ := by
    rcases hFwd with hem | ⟨⟨⟨hP₁, hR⟩, hLoc⟩, hD⟩
    · have hLnil : L = [] := List.isEmpty_iff.mp hem
      have heq : f₂ = P.f₁ := by
        simp [f₂, hLnil, LoadStore.stage2With, LsPlan.dropDefs_nil, ImmFold.mapFuncM_eq, ImmFold.mapFunc_nil]
      rw [heq]; exact FuncSim.ofEqSub (FuncSim.refl (fundH c I) _)
    · have hP₁' : hPre P.f₁ = true := by
        by_cases hs : P.f₁ = f_s
        · simp only [hs, ite_true] at hP₁; rw [hs]; exact hP₁
        · simp only [hs, ite_false] at hP₁; exact hP₁
      have hR' : MemAvail.hintOk c.structs P.f₁ Pr P.R = true := by
        by_cases hs : P.f₁ = f_s
        · simp only [hs, ite_true] at hR; simp only [Pr, hs]; exact hR
        · simp only [hs, ite_false] at hR; exact hR
      have hLoc' : LoadStore.locatedB P.f₁ L = true := by
        by_cases hs : P.f₁ = f_s
        · simp only [hs, ite_true] at hLoc; simp only [L, Pr, hs]; exact hLoc
        · simp only [hs, ite_false] at hLoc; exact hLoc
      have hD' : Cfg.AdceH.checkFuncNoPre c.structs globals (ImmFold.mapFunc L P.f₁) f₂ = true := by
        rw [ImmFold.mapFuncM_eq] at hD; exact hD
      have hP' := MapFuncPre.hPreWith_mapFunc hP₁' ((LoadStore.locatedB_sound hP₁' hLoc').covered hP₁')
      exact FuncSimV.trans (FuncSim.ofEqSub (Cfg.AdceH.checkFuncNoPre_sound hP' hD' c I rfl hg))
        (LsFwd.fwdSim hP₁' (LsFacts.privRoots_ok hP₁') hR' (LsFwd.fwdWf_of hP₁' (LoadStore.locatedB_sound hP₁' hLoc')))
  have hGsim : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₃ f₂ := by
    rcases hG with hem | hG
    · have hfnil : folds = [] := List.isEmpty_iff.mp hem
      have heq : f₃ = f₂ := by
        simp [f₃, hfnil, LoadStore.stage2With, LsPlan.dropDefs_nil, ImmFold.mapFuncM_eq, ImmFold.mapFunc_nil]
      rw [heq]; exact FuncSim.refl (fundH c I) _
    · exact AggAlias.checkFunc_sound hG c I rfl hg
  exact FuncSimV.trans (FuncSim.ofEqSub hGsim) (FuncSimV.trans h2sim h1sim)

/-- Intermediate stage after `ObjSplit` + `ObjLs` hops 1-4 + `LsCover`. -/
def stageCov (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : HFunc :=
  let f_s := splitFunc structs f f'
  let f₃ := (checkHops1to4 structs globals f_s f').2
  LsCover.dropCov structs f₃ f'

/-- Intermediate stage after `LsDead`. -/
def stageDead (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : HFunc :=
  let fc := stageCov structs globals f f'
  LsPlan.dropStores (LsPlan.deadVals structs fc f') fc f'

/-- Full check: `splitOk` → `ObjLs` hops 1-4 → `LsCover.covOk` → `LsDead.deadOk` → `AdceNorm.checkFunc`. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  let f_s := splitFunc structs f f'
  let (ok14, f₃) := checkHops1to4 structs globals f_s f'
  let f_cov := LsCover.dropCov structs f₃ f'
  let D := LsPlan.deadVals structs f_cov f'
  let f₄ := LsPlan.dropStores D f_cov f'
  if !Cfg.AdceNorm.checkFunc structs globals f₄ f' then false
  else
    (decide (f_s = f) || splitOk structs f f_s) &&
    ok14 &&
    (decide (f_cov = f₃) || LsCover.covOk structs f₃ f_cov) &&
    (D.isEmpty || LsDead.deadOk structs D f_cov f₄)

/-- Diagnostic for `ObjSplit.checkFunc`. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  let f_s := splitFunc structs f f'
  let (ok14, f₃) := checkHops1to4 structs globals f_s f'
  let f_cov := LsCover.dropCov structs f₃ f'
  let D := LsPlan.deadVals structs f_cov f'
  let f₄ := LsPlan.dropStores D f_cov f'
  if !(decide (f_s = f) || splitOk structs f f_s) then some "aggregate store split failed"
  else if !ok14 then some "forwarded loads check failed after aggregate store split"
  else if !(decide (f_cov = f₃) || LsCover.covOk structs f₃ f_cov) then
    LsCover.whyCov structs f₃ f_cov |>.map ("covered object stores: " ++ ·)
  else if !(D.isEmpty || LsDead.deadOk structs D f_cov f₄) then some "dead stores check failed"
  else if !Cfg.AdceNorm.checkFunc structs globals f₄ f' then some "dead code after object store split failed"
  else none

def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals f f'

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' := by
  let p3 (f : HFunc) : HFunc :=
    match S'.module.func? f.name with
    | some f' => if f' = f then f else stageCov S'.module.structs S'.module.globals f f'
    | none => f
  let p4 (f : HFunc) : HFunc :=
    match S'.module.func? f.name with
    | some f' => if f' = f then f else stageDead S'.module.structs S'.module.globals f f'
    | none => f
  have hn3 : ∀ f, (p3 f).name = f.name := fun f => by
    simp only [p3]
    cases S'.module.func? f.name with
    | none => rfl
    | some f' =>
      by_cases hfe : f' = f
      · simp [hfe]
      · simp [hfe, stageCov, LsCover.dropCov_name, checkHops1to4_name, splitFunc_name]
  have hn4 : ∀ f, (p4 f).name = f.name := fun f => by
    simp only [p4]
    cases S'.module.func? f.name with
    | none => rfl
    | some f' =>
      by_cases hfe : f' = f
      · simp [hfe]
      · simp [hfe, stageDead, LsPlan.dropStores_name, stageCov, LsCover.dropCov_name, checkHops1to4_name, splitFunc_name]
  have hok_mem : ∀ f ∈ pre, ∃ f', S'.module.func? f.name = some f' ∧
      (f' = f ∨ checkFunc S'.module.structs S'.module.globals f f' = true) := fun f hf => by
    have ha := List.all_eq_true.mp h f hf
    cases hq : S'.module.func? f.name with
    | none => simp [hq] at ha
    | some f' =>
      simp only [hq, Bool.or_eq_true, decide_eq_true_eq] at ha
      exact ⟨f', rfl, ha⟩
  refine ObjLs.secWitness_sound hn3 hn4 ?_ ?_ ?_
  · intro f hf I
    obtain ⟨f', hq, heq | hc⟩ := hok_mem f hf
    · simp only [p3, hq, heq, ite_true]
      exact FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) _)
    · by_cases hfe : f' = f
      · simp only [p3, hq, hfe, ite_true]
        exact FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) _)
      · simp only [p3, hq, hfe, ite_false, stageCov]
        unfold checkFunc at hc
        dsimp only at hc
        split at hc
        · cases hc
        · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨hsp, h14⟩, hcov⟩, -⟩ := hc
          have hsim_sp : FuncSimV S'.ctx I (splitFunc S'.module.structs f f') f := by
            rcases hsp with hEq | hOk
            · rw [hEq]; exact FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) _)
            · exact FuncSim.ofEqSub (splitSim hOk)
          have hsim_14 : FuncSimV S'.ctx I (checkHops1to4 S'.module.structs S'.module.globals
              (splitFunc S'.module.structs f f') f').2 (splitFunc S'.module.structs f f') :=
            checkHops1to4_sound h14 S'.ctx I rfl rfl
          have hsim_cov : FuncSimV S'.ctx I
              (LsCover.dropCov S'.module.structs (checkHops1to4 S'.module.structs S'.module.globals
                (splitFunc S'.module.structs f f') f').2 f')
              (checkHops1to4 S'.module.structs S'.module.globals (splitFunc S'.module.structs f f') f').2 := by
            rcases hcov with hEq | hOk
            · rw [hEq]; exact FuncSim.ofEqSub (FuncSim.refl (fundH S'.ctx I) _)
            · exact LsCover.covSim hOk
          exact FuncSimV.trans hsim_cov (FuncSimV.trans hsim_14 hsim_sp)
  · intro f hf I
    obtain ⟨f', hq, heq | hc⟩ := hok_mem f hf
    · simp only [p3, p4, hq, heq, ite_true]
      exact FuncSim.refl (fundInjW S'.ctx I) _
    · by_cases hfe : f' = f
      · simp only [p3, p4, hq, hfe, ite_true]
        exact FuncSim.refl (fundInjW S'.ctx I) _
      · simp only [p3, p4, hq, hfe, ite_false, stageDead]
        unfold checkFunc at hc
        dsimp only at hc
        split at hc
        · cases hc
        · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
          obtain ⟨-, hdead⟩ := hc
          rcases hdead with hem | hOk
          · have hem' : LsPlan.deadVals S'.module.structs (stageCov S'.module.structs S'.module.globals f f') f' = [] :=
              List.isEmpty_iff.mp hem
            rw [hem', LsPlan.dropStores_nil]
            exact FuncSim.refl (fundInjW S'.ctx I) _
          · exact LsDeadSim.deadOk_sound hOk
  · intro f hf
    obtain ⟨f', hq, heq | hc⟩ := hok_mem f hf
    · exact ⟨f', hq, .inl (by simp [p4, hq, heq])⟩
    · by_cases hfe : f' = f
      · exact ⟨f', hq, .inl (by simp [p4, hq, hfe])⟩
      · refine ⟨f', hq, .inr ?_⟩
        simp only [p4, hq, hfe, ite_false, stageDead, stageCov]
        unfold checkFunc at hc
        dsimp only at hc
        split at hc
        · cases hc
        · rename_i hnorm
          simpa using hnorm

theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    H.ObjRefines (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object) h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-- Witness-passing `FuncSimV` helper for `GenInstance.lean`: composes `splitOk` + `ObjLs.checkHopA` + `LsCover.covOk`. -/
theorem witnessHopV {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' f_s f₁ f₂ f₃ f_cov : HFunc} {X : List (Nat × Nat)} {R : MemAvail.Entry} {L : List (Nat × Operand)}
    (hSp : f_s = f ∨ splitOk structs f f_s = true)
    (hA : f₂ = f_s ∨ ObjLs.checkHopA structs globals f_s f' f₁ f₂ X R L = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hG : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₃ f₂)
    (hCov : f_cov = f₃ ∨ LsCover.covOk structs f₃ f_cov = true) :
    FuncSimV c I f_cov f := by
  subst hc
  have h1 : FuncSimV c I f_s f := by
    rcases hSp with rfl | hOk
    · exact FuncSim.ofEqSub (FuncSim.refl (fundH c I) _)
    · exact FuncSim.ofEqSub (splitSim hOk)
  have h2 : FuncSimV c I f₃ f_s := by
    rcases hA with rfl | hOk
    · exact FuncSim.ofEqSub hG
    · exact ObjLs.witnessHopVFast hOk c I rfl hg hG
  have h3 : FuncSimV c I f_cov f₃ := by
    rcases hCov with rfl | hOk
    · exact FuncSim.ofEqSub (FuncSim.refl (fundH c I) _)
    · exact LsCover.covSim hOk
  exact FuncSimV.trans h3 (FuncSimV.trans h2 h1)

end Fe.Sonatina.Stage3.Place.ObjSplit
