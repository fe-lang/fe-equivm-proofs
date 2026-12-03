import Fe.Sonatina.Stage3.Steps.ExpandAbiLeaf
import Fe.Sonatina.Stage3.Steps.MemLegInv
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Steps.SchemasEval
import Fe.Sonatina.Cfg.ConvTests

/-!
# The invariants of the aggregate ABI expansion (`s3/s5`)

What the simulation of a changed function by its output carries, and the lemmas that keep it:

* `REnv keys ren e' e`: the output's environment read through the renaming has the input's values, on
  the definitions of the input that are bound.  The renaming is one-to-one on the
  keys (`checkFuncE`), so a definition of the output that is the image of a key, and of nothing else,
  leaves the others alone, and a definition that is no image (`aux`) leaves all of them alone.
* `MakeAt f' d ty args`, `AggOk`: an `agg.make` of the output that is in scope is bound to the
  aggregate of its operands' values, which are still those (`no_clobber`): what lets a leaf be read from
  the operand of the `agg.make` the aggregate was made by.
* the statements of a window are pure: `exec_aggMake`, `exec_extract`.
-/

namespace Fe.Sonatina.Stage3.Place.ExpandAbi

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of root_anc ops_domAt domAt_trans stmtAt_of_hblock)

/-! ## The environment relation -/

/-- The output's environment, read through `ren` at the keys, has the input's values. -/
def REnv (keys : List Nat) (ren : Nat → Nat) (e' e : HEnv) : Prop :=
  ∀ k ∈ keys, ∀ v, e[k]? = some v → e'[ren k]? = some v

theorem REnv.empty (keys : List Nat) (ren : Nat → Nat) : REnv keys ren {} {} :=
  fun _ _ v h => by simp at h

/-- `ren` is one-to-one on the keys. -/
def Inj1 (keys : List Nat) (ren : Nat → Nat) : Prop :=
  ∀ k₁ ∈ keys, ∀ k₂ ∈ keys, ren k₁ = ren k₂ → k₁ = k₂

/-- A key defined in both: the output at its image, the input at the key. -/
theorem REnv.insert_img {keys : List Nat} {ren : Nat → Nat} {e' e : HEnv} (he : REnv keys ren e' e)
    (hinj : Inj1 keys ren) {d : Nat} (hd : d ∈ keys) (v : H.Val) :
    REnv keys ren (e'.insert (ren d) v) (e.insert d v) := by
  intro k hk w hw
  rw [insert_get] at hw
  rw [insert_get]
  by_cases h : d = k
  · subst h
    rw [ite_eq_left rfl] at hw
    rw [ite_eq_left rfl]
    exact hw
  · have h' : ren d ≠ ren k := fun hh => h (hinj d hd k hk hh)
    rw [ite_eq_right h] at hw
    rw [ite_eq_right h']
    exact he k hk w hw

/-- A definition of the output that is no image: the input is as it was. -/
theorem REnv.insert_aux {keys : List Nat} {ren : Nat → Nat} {e' e : HEnv} (he : REnv keys ren e' e)
    {x : Nat} (hx : ∀ k ∈ keys, ren k ≠ x) (v : H.Val) : REnv keys ren (e'.insert x v) e := by
  intro k hk w hw
  rw [insert_get, ite_eq_right (fun h => hx k hk h.symm)]
  exact he k hk w hw

theorem REnv.of_frame {keys : List Nat} {ren : Nat → Nat} {e' e e₁' : HEnv} (he : REnv keys ren e' e)
    (hf : ∀ k ∈ keys, ∀ v, e[k]? = some v → e₁'[ren k]? = e'[ren k]?) : REnv keys ren e₁' e :=
  fun k hk v hv => (hf k hk v hv).trans (he k hk v hv)

/-! ## Binding -/

/-- Binding the same values to the same declarations, each a key the renaming leaves alone. -/
theorem REnv.bindVals {keys : List Nat} {ren : Nat → Nat} {e' e : HEnv} (he : REnv keys ren e' e)
    (hinj : Inj1 keys ren) (structs : List (String × List Ty)) {ds : List (Nat × Ty)}
    {vs : List H.Val} (hds : ∀ d ∈ ds, d.1 ∈ keys ∧ ren d.1 = d.1) {e₁' : HEnv}
    (h : H.bindVals structs e' ds vs = some e₁') :
    ∃ e₁, H.bindVals structs e ds vs = some e₁ ∧ REnv keys ren e₁' e₁ := by
  obtain ⟨hlen, hfit, rfl⟩ := Cfg.AdceH.bindVals_iff.mp h
  refine ⟨_, Cfg.AdceH.bindVals_iff.mpr ⟨hlen, hfit, rfl⟩, ?_⟩
  have : ∀ (zs : List ((Nat × Ty) × H.Val)) (e' e : HEnv), REnv keys ren e' e →
      (∀ z ∈ zs, z.1.1 ∈ keys ∧ ren z.1.1 = z.1.1) →
      REnv keys ren (zs.foldl (fun env x => env.insert x.1.1 x.2) e')
        (zs.foldl (fun env x => env.insert x.1.1 x.2) e) := by
    intro zs
    induction zs with
    | nil => intro e' e he _; exact he
    | cons z zs ih =>
      intro e' e he hz
      simp only [List.foldl_cons]
      refine ih _ _ ?_ (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz'))
      obtain ⟨hk, hr⟩ := hz z (List.mem_cons_self ..)
      have := he.insert_img hinj hk z.2
      rwa [hr] at this
  exact this _ _ _ he (fun z hz => hds z.1 (List.of_mem_zip hz).1)

/-- The value bound to the `i`-th declaration, when the declarations are distinct. -/
theorem bindVals_nth {structs : List (String × List Ty)} {e e₁ : HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} (hnd : (ds.map (·.1)).Nodup) (h : H.bindVals structs e ds vs = some e₁)
    {i : Nat} {d : Nat × Ty} {v : H.Val} (hd : ds[i]? = some d) (hv : vs[i]? = some v) :
    e₁[d.1]? = some v := by
  obtain ⟨hlen, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp h
  have hz : ((d, v) : (Nat × Ty) × H.Val) ∈ ds.zip vs := by
    have hdi := (List.getElem?_eq_some_iff.mp hd)
    have hvi := (List.getElem?_eq_some_iff.mp hv)
    refine List.mem_iff_getElem?.mpr ⟨i, ?_⟩
    simp [List.getElem?_zip_eq_some, hd, hv]
  obtain ⟨y, hy, hyk, hr⟩ := foldl_bind_last
    (g := fun (m : H.HEnv) (x : (Nat × Ty) × H.Val) => m.insert x.1.1 x.2)
    (fun x => x.1.1) (fun x => x.2) (fun m x => rfl) (ds.zip vs) e d.1
    (List.mem_map_of_mem hz)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
  have hj1 : ds[j]? = some y.1 := by
    have := (List.getElem?_zip_eq_some.mp hj).1
    exact this
  have hj2 : vs[j]? = some y.2 := (List.getElem?_zip_eq_some.mp hj).2
  have hij : j = i := by
    have hm1 : (ds.map (·.1))[j]? = some y.1.1 := by simp [List.getElem?_map, hj1]
    have hm2 : (ds.map (·.1))[i]? = some d.1 := by simp [List.getElem?_map, hd]
    have hjl : j < (ds.map (·.1)).length := by
      simpa using (List.getElem?_eq_some_iff.mp hj1).1
    exact (hnd.getElem?_inj hjl).mp (by rw [hm1, hm2, hyk])
  subst hij
  have hyd : y.1 = d := by rw [hj1] at hd; exact Option.some.inj hd
  have hyv : y.2 = v := by rw [hj2] at hv; exact Option.some.inj hv
  rw [hr, hyv]


/-! ## Scope in a function -/

theorem block_of_mem {f : HFunc} (hP : hPre f = true) {blk : HBlock} (h : blk ∈ f.blocks) :
    f.block? blk.id = some blk := by
  have hnd : (f.blocks.map (·.id)).Nodup := by
    have := hPre_ids hP
    simpa [skel_blocks, List.map_map, Function.comp_def, H.HBlock.skel] using this
  exact MemLeg.find?_of_nodup_mem (fun b : HBlock => b.id) hnd h

/-- A value in scope at a point is no result of a statement from that point on. -/
theorem scope_ne {f : HFunc} (hP : hPre f = true) {b k k' x v : Nat}
    (hx : DomAt f.skel f.dom b k x) (hv : StmtAt f.skel b k' v) (hk : k ≤ k') : x ≠ v := by
  intro hxv
  subst hxv
  rcases (domAt_stmt (uniqueDefs_of hP) hv).mp hx with ⟨-, hlt⟩ | ⟨hne, -⟩
  · omega
  · exact hne rfl

theorem domAt_mono {F : Func} {T : Steps.DomTree} {b k x : Nat} (h : DomAt F T b k x) :
    DomAt F T b (k + 1) x := by
  rcases h with hp | ⟨blk, hb, hphi | ⟨j, hj, s, hs, hv⟩⟩ | hanc
  · exact Or.inl hp
  · exact Or.inr (Or.inl ⟨blk, hb, Or.inl hphi⟩)
  · exact Or.inr (Or.inl ⟨blk, hb, Or.inr ⟨j, Nat.lt_succ_of_lt hj, s, hs, hv⟩⟩)
  · exact Or.inr (Or.inr hanc)

theorem domAt_result {f : HFunc} (hP : hPre f = true) {b k v : Nat} (hS : StmtAt f.skel b k v) :
    DomAt f.skel f.dom b (k + 1) v :=
  (domAt_stmt (uniqueDefs_of hP) hS).mpr (.inl ⟨rfl, Nat.lt_succ_self _⟩)

/-! ## The `agg.make`s of the output -/

/-- `d` is the result of an `agg.make ty args` of the function, whose operands are in scope there. -/
def MakeAt (f : HFunc) (d : Nat) (ty : Ty) (args : List AggArg) : Prop :=
  ∃ bd kd blk s, f.block? bd = some blk ∧ blk.body[kd]? = some s ∧ s.dsts.map (·.1) = [d] ∧
    s.inst = .aggMake ty args ∧ ∀ x, AggArg.op (.var x) ∈ args → DomAt f.skel f.dom bd kd x

theorem makesOf_make {f : HFunc} (hP : hPre f = true) {d : Nat} {ty : Ty} {args : List AggArg}
    (h : (makesOf (Steps.defsOf f.skel) (Steps.domTree f.skel) f).find? d = some (ty, args)) :
    MakeAt f d ty args := by
  unfold makesOf at h
  rw [Steps.NatMap.find?_ofList] at h
  have hm := Steps.mem_of_lookup h
  simp only [List.mem_flatMap, List.mem_filterMap] at hm
  obtain ⟨blk, hblk, ⟨s, k⟩, hsk, hmatch⟩ := hm
  have hk : blk.body[k]? = some s := List.mem_zipIdx_iff_getElem?.mp hsk
  obtain ⟨hd, hinst, hops⟩ : s.dsts.map (·.1) = [d] ∧ s.inst = .aggMake ty args ∧
      argsInScope (Steps.defsOf f.skel) (Steps.domTree f.skel) blk.id k args = true := by
    obtain ⟨dsts, inst⟩ := s
    simp only at hmatch ⊢
    split at hmatch
    · rename_i d' snd ty' args'
      split at hmatch
      · rename_i hall
        simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
        obtain ⟨rfl, rfl, rfl⟩ := hmatch
        exact ⟨by simp, rfl, hall⟩
      · cases hmatch
    · cases hmatch
  refine ⟨blk.id, k, blk, s, block_of_mem hP hblk, hk, hd, hinst, ?_⟩
  intro x hx
  have := List.all_eq_true.mp hops _ hx
  simp only at this
  exact Steps.useOk_sound (by simpa [skel_blocks, List.map_map, Function.comp_def, H.HBlock.skel] using hPre_ids hP) this

/-- The `agg.make`s of the function in scope at the point before statement `k` of block `b` are bound to
    the aggregate of their operands' values, which are still those. -/
def AggOk (c : H.Ctx) (f : HFunc) (b k : Nat) (e : HEnv) : Prop :=
  ∀ d ty args, MakeAt f d ty args → DomAt f.skel f.dom b k d →
    ∃ vs, e[d]? = some (.agg vs) ∧ args.mapM (H.evalAggArg c e) = some vs

theorem evalAggArg_frame {c : H.Ctx} {e e₁ : HEnv} {args : List AggArg}
    (h : ∀ x, AggArg.op (.var x) ∈ args → e₁[x]? = e[x]?) :
    args.mapM (H.evalAggArg c e₁) = args.mapM (H.evalAggArg c e) := by
  apply mapM_congr_some
  intro a ha
  cases a with
  | op o =>
    cases o with
    | var x => simpa [H.evalAggArg, H.evalOp] using h x ha
    | imm b v => rfl
  | zero ty => rfl

/-- A statement of the block: from the point before it to the point after it. -/
theorem aggOk_step {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {s : HStmt}
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vs : List H.Val} (hok : AggOk c f b k e)
    (hbind : H.bindVals c.structs e s.dsts vs = some e₁)
    (hmake : ∀ ty args, s.inst = .aggMake ty args →
      ∃ vals, args.mapM (H.evalAggArg c e) = some vals ∧ vs = [.agg vals]) :
    AggOk c f b (k + 1) e₁ := by
  intro d ty args hmk hdom
  obtain ⟨bd, kd, blkd, sd, hbd, hsd, hdsts, hinst, hops⟩ := hmk
  have hU := uniqueDefs_of hP
  have hSd : StmtAt f.skel bd kd d := stmtAt_of_hblock hbd hsd (by simp [hdsts])
  have hSk : ∀ x ∈ s.dsts.map (·.1), StmtAt f.skel b k x := fun x hx => stmtAt_of_hblock hb hs hx
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hsk : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
  rcases domAt_succ hbs hsk hdom with hold | hnew
  · obtain ⟨vs₀, hd0, hargs0⟩ := hok d ty args ⟨bd, kd, blkd, sd, hbd, hsd, hdsts, hinst, hops⟩ hold
    have hfr : ∀ x, DomAt f.skel f.dom b k x → e₁[x]? = e[x]? := fun x hx =>
      (bindVals_get hbind).1 x (fun hm => scope_ne hP hx (hSk x hm) (Nat.le_refl _) rfl)
    have hbef : Steps.Before f.dom bd kd b k := by
      rcases (domAt_stmt hU hSd).mp hold with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
      · exact .inl ⟨h1, h2⟩
    refine ⟨vs₀, by rw [hfr d hold]; exact hd0, ?_⟩
    rw [evalAggArg_frame (fun x hx => hfr x
      (Steps.Schemas.domAt_trans hroot hre (hops x hx) hbef))]
    exact hargs0
  · obtain ⟨hbb, hkk⟩ := (hSk d hnew).unique hU hSd
    subst hbb hkk
    obtain rfl : sd = s := by rw [hbd] at hb; cases hb; rw [hs] at hsd; exact (Option.some.inj hsd).symm
    obtain ⟨vals, hvals, rfl⟩ := hmake ty args hinst
    obtain ⟨T, hdst⟩ : ∃ T, sd.dsts = [(d, T)] := by
      cases hh : sd.dsts with
      | nil => rw [hh] at hdsts; simp at hdsts
      | cons q qs =>
        cases qs with
        | nil => rw [hh] at hdsts; simp at hdsts; exact ⟨q.2, by rw [← hdsts]⟩
        | cons q' qs' => rw [hh] at hdsts; simp at hdsts
    rw [hdst] at hbind
    obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbind
    simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil]
    refine ⟨vals, by simp [], ?_⟩
    rw [evalAggArg_frame (e := e) (fun x hx => ?_)]
    · exact hvals
    · simp only [insert_get]
      rw [ite_eq_right]
      exact fun hxd => scope_ne hP (hops x hx) (hSk d hnew) (Nat.le_refl _) hxd.symm

/-- Entering a block from a predecessor: the phis are bound, and no `agg.make` in scope is touched. -/
theorem aggOk_enter {c : H.Ctx} {f : HFunc} (hP : hPre f = true) {p b : Nat} {pblk blk : HBlock}
    (hpb : f.block? p = some pblk) (hb : f.block? b = some blk)
    (hp : (f.dom.reach.find? p).isSome = true) (hedge : Steps.Edge f.skel p b)
    {e e₁ : HEnv} {vs : List H.Val} (hok : AggOk c f p pblk.body.length e)
    (hbind : H.bindVals c.structs e (blk.phis.map fun φ => (φ.dst, φ.ty)) vs = some e₁) :
    AggOk c f b 0 e₁ := by
  intro d ty args hmk hdom
  obtain ⟨bd, kd, blkd, sd, hbd, hsd, hdsts, hinst, hops⟩ := hmk
  have hU := uniqueDefs_of hP
  have hv := hPre_valid hP
  have hSd : StmtAt f.skel bd kd d := stmtAt_of_hblock hbd hsd (by simp [hdsts])
  have hpbs : f.skel.block? p = some pblk.skel := by rw [skel_block?, hpb]; rfl
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hrb : (f.dom.reach.find? b).isSome = true := (Steps.DomTree.valid_edge hv hp hedge).1
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hrb
  have hdomP : DomAt f.skel f.dom p pblk.body.length d := by
    have := domAt_edge hU hv hp hedge hpbs hSd hdom
    simpa [H.HBlock.skel] using this
  obtain ⟨vs₀, hd0, hargs0⟩ := hok d ty args ⟨bd, kd, blkd, sd, hbd, hsd, hdsts, hinst, hops⟩ hdomP
  have hfr := (bindVals_get hbind).1
  have hdn : d ∉ (blk.phis.map fun φ => (φ.dst, φ.ty)).map (·.1) := by
    intro hm
    obtain ⟨q, hq, hqd⟩ := List.mem_map.mp hm
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hq
    exact hSd.not_phi hU (blk := blk.skel) (List.mem_map_of_mem (List.mem_of_find?_eq_some hb))
      (φ := φ) (by simpa [H.HBlock.skel] using hφ) hqd
  have hbef : Steps.Before f.dom bd kd b 0 := by
    rcases (domAt_stmt hU hSd).mp hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h2 (Nat.not_lt_zero _)
    · exact .inl ⟨h1, h2⟩
  refine ⟨vs₀, by rw [hfr d hdn]; exact hd0, ?_⟩
  rw [evalAggArg_frame (e := e) (fun x hx => hfr x (fun hm => ?_))]
  · exact hargs0
  · obtain ⟨q, hq, hqx⟩ := List.mem_map.mp hm
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hq
    exact no_clobber_phi hU (blk := blk.skel) hroot hre hbs
      (List.mem_map.mpr ⟨φ, by simpa [H.HBlock.skel] using hφ, hqx⟩) hSd hdom (hops x hx)

/-! ## Running the statements of a window -/

section exec

variable {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}

theorem stepInst_extractConst_ok {env : HEnv} {st st₁ : H.State} {a : Operand} {i : Nat}
    {vs : List H.Val} (h : H.stepInst c I env st (.extractConst a i) = .ok vs st₁) :
    ∃ fs w, H.evalOp env a = some (.agg fs) ∧ fs[i]? = some w ∧ vs = [w] ∧ st₁ = st := by
  simp only [H.stepInst] at h
  split at h
  · next fs hfs =>
    split at h
    · next v hv =>
      cases h
      exact ⟨fs, v, hfs, hv, rfl, rfl⟩
    · cases h
  · cases h
  · cases h

theorem stepInst_aggMake_ok {env : HEnv} {st st₁ : H.State} {ty : Ty} {args : List AggArg}
    {vs : List H.Val} (h : H.stepInst c I env st (.aggMake ty args) = .ok vs st₁) :
    ∃ vals, args.mapM (H.evalAggArg c env) = some vals ∧ Ty.vType c.structs sizeFuel ty = true ∧
      (H.Val.agg vals).fitsIn c.structs ty = true ∧ vs = [.agg vals] ∧ st₁ = st := by
  simp only [H.stepInst] at h
  split at h
  · next vals hvals =>
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true] at hc
      exact ⟨vals, hvals, Ty.vType_of_hType _ _ _ hc.1, hc.2, rfl, rfl⟩
    · split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true] at hc
        exact ⟨vals, hvals, hc.1.2, hc.2, rfl, rfl⟩
      · cases h
  · cases h

/-- A run of `extract_value`: the aggregate, the field, the binding, the rest. -/
theorem exec_extract {env : HEnv} {st : H.State} {rest : List HStmt} {o : (HLang c I).BO}
    {d : List (Nat × Ty)} {a : Operand} {i : Nat}
    (h : ExecBodyO (HLang c I) C env (⟨d, .extractConst a i⟩ :: rest) st o) :
    ∃ fs w env₁, H.evalOp env a = some (.agg fs) ∧ fs[i]? = some w ∧
      H.bindVals c.structs env d [w] = some env₁ ∧ ExecBodyO (HLang c I) C env₁ rest st o := by
  obtain ⟨vs, st₁, env₁, hi, hb, hr⟩ := ConvTests.execBodyO_extract.mp h
  obtain ⟨fs, w, ha, hw, rfl, rfl⟩ := stepInst_extractConst_ok hi
  exact ⟨fs, w, env₁, ha, hw, hb, hr⟩

/-- A run of `agg.make`. -/
theorem exec_aggMake {env : HEnv} {st : H.State} {rest : List HStmt} {o : (HLang c I).BO}
    {d : List (Nat × Ty)} {ty : Ty} {args : List AggArg}
    (h : ExecBodyO (HLang c I) C env (⟨d, .aggMake ty args⟩ :: rest) st o) :
    ∃ vals env₁, args.mapM (H.evalAggArg c env) = some vals ∧ Ty.vType c.structs sizeFuel ty = true ∧
      (H.Val.agg vals).fitsIn c.structs ty = true ∧ H.bindVals c.structs env d [.agg vals] = some env₁ ∧
      ExecBodyO (HLang c I) C env₁ rest st o := by
  obtain ⟨vs, st₁, env₁, hi, hb, hr⟩ := ConvTests.execBodyO_aggMake.mp h
  obtain ⟨vals, hvals, hT, hf, rfl, rfl⟩ := stepInst_aggMake_ok hi
  exact ⟨vals, env₁, hvals, hT, hf, hb, hr⟩

end exec

end Fe.Sonatina.Stage3.Place.ExpandAbi
